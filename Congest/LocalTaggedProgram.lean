import Congest.LocalWalkProgram

/-!
# Local transport of token metadata

The capped token batch can carry a token's locally held metadata in the same
message. Stripping the metadata gives exactly the identifier-only program.
The receiver records the transmitted value and preserves it while forwarding.
This is used for finalization residues and successful-path counts.
-/

namespace Congest.LocalTaggedProgram

open NetworkProgram NetworkProgram.Program Finset

universe u
variable {Id Token Data : Type u} [LinearOrder Id] [LinearOrder Token]

structure Memory (Id Token Data : Type u) where
  transport : LocalWalkProgram.Memory Id Token
  value : Token → Data
  received : Id → Token → Option Data

abbrev Frame (Id Token Data : Type u) : View Id → Type u := fun _ => Memory Id Token Data

def prepare (B : ℕ) (view : View Id) (memory : Memory Id Token Data) : Memory Id Token Data :=
  { memory with
    transport := LocalWalkProgram.prepare B view memory.transport
    received := fun _ _ => none }

def slotRound : LocalRound (Frame Id Token Data) (Frame Id Token Data) (Token × Data) where
  send := fun view memory port =>
    (LocalWalkProgram.slotRound.send view memory.transport port).map (fun i => (i,memory.value i))
  update := fun view memory inbox =>
    { memory with
      transport := LocalWalkProgram.slotRound.update view memory.transport
        (fun port => (inbox port).map Prod.fst)
      received := fun w => if hw : w ∈ view.neighbors then
        match inbox ⟨w,hw⟩ with
        | none => memory.received w
        | some (i,d) => Function.update (memory.received w) i (some d)
        else memory.received w }

def finish (view : View Id) (memory : Memory Id Token Data) : Memory Id Token Data :=
  { memory with
    transport := LocalWalkProgram.finish view memory.transport
    value := fun i => match LocalWalkProgram.firstSender view memory.transport i with
      | none => memory.value i
      | some w => (memory.received w i).getD (memory.value i) }

def batch (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    Program Id (Frame Id Token Data) (Frame Id Token Data) :=
  (Program.local (Id := Id) (prepare B)).seq
    (((Program.exchange (Token × Data) bits encode slotRound).iterate B).seq (Program.local finish))

theorem batch_rounds [Fintype Id] (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    (batch (Id := Id) B bits encode).rounds = B := by
  simp [batch,Program.rounds,Program.iterate_rounds]

theorem batch_bits [Fintype Id] (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    (batch (Id := Id) B bits encode).maxBits ≤ bits := by
  simpa [batch,Program.maxBits] using
    Program.iterate_bits (Program.exchange (Token × Data) bits encode slotRound) B

/-- Receiver-side coherence is maintained using the received message value;
the reference metadata map occurs only in the proof. -/
theorem update_receipts (view : View Id) (memory : Memory Id Token Data)
    (inbox : Port view → Option (Token × Data)) (metadata : Token → Data)
    (hprior : ∀ w i, memory.received w i =
      if i ∈ memory.transport.arrivals w then some (metadata i) else none)
    (hincoming : ∀ port i d, inbox port = some (i,d) → d = metadata i) :
    ∀ w i, (slotRound.update view memory inbox).received w i =
      if i ∈ (slotRound.update view memory inbox).transport.arrivals w
      then some (metadata i) else none := by
  intro w i
  by_cases hw : w ∈ view.neighbors
  · cases hm : inbox ⟨w,hw⟩ with
    | none => simpa [slotRound,LocalWalkProgram.slotRound,hw,hm] using hprior w i
    | some message =>
      rcases message with ⟨j,d⟩
      have hd := hincoming ⟨w,hw⟩ j d hm
      subst d
      by_cases hji : j = i
      · subst j
        simp [slotRound,LocalWalkProgram.slotRound,hw,hm]
      · simp [slotRound,LocalWalkProgram.slotRound,hw,hm,hji,Ne.symm hji,hprior]
  · simpa [slotRound,LocalWalkProgram.slotRound,hw] using hprior w i

theorem finish_value_arrived (view : View Id) (memory : Memory Id Token Data)
    (metadata : Token → Data)
    (hreceipts : ∀ w i, memory.received w i =
      if i ∈ memory.transport.arrivals w then some (metadata i) else none)
    (i : Token) (hi : i ∈ LocalWalkProgram.arrived view memory.transport) :
    (finish view memory).value i = metadata i := by
  cases hs : LocalWalkProgram.firstSender view memory.transport i with
  | none =>
    exact False.elim ((LocalWalkProgram.firstSender_eq_none _ _ _).mp hs hi)
  | some w =>
    have hm : i ∈ memory.transport.arrivals w := by
      simpa [LocalWalkProgram.firstSender] using List.find?_some hs
    simp [finish,hs,hreceipts,hm]

section Interpretation

variable [Fintype Id] [Fintype Token] (G : SimpleGraph Id) [DecidableRel G.Adj]

def slotRun (state : Global G (Frame Id Token Data)) : ℕ → Global G (Frame Id Token Data) :=
  Capacity.run (fun _ => roundEval G slotRound) state

theorem round_transport (state : Global G (Frame Id Token Data)) (v : Id) :
    (roundEval G slotRound state v).transport =
      roundEval G LocalWalkProgram.slotRound (fun u => (state u).transport) v := by
  change LocalWalkProgram.slotRound.update (view G v) (state v).transport
    (fun port => (inbox G slotRound state v port).map Prod.fst) = _
  congr 1
  funext port
  simp [inbox,slotRound,Option.map_map,Function.comp_def]

theorem slotRun_transport (state : Global G (Frame Id Token Data)) (t : ℕ) :
    (fun v => (slotRun G state t v).transport) =
      LocalWalkProgram.slotRun G (fun v => (state v).transport) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext v
    change (roundEval G slotRound (slotRun G state t) v).transport = _
    rw [round_transport,ih]
    rfl

theorem slotRun_value (state : Global G (Frame Id Token Data)) (t : ℕ) (v : Id) :
    (slotRun G state t v).value = (state v).value := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem outgoing_metadata (state : Global G (Frame Id Token Data)) (metadata : Token → Data)
    (hvalues : ∀ v i, i ∈ (state v).transport.resident → (state v).value i = metadata i)
    (v : Id) (port : Port (view G v)) (i : Token) (d : Data)
    (hm : inbox G slotRound state v port = some (i,d)) : d = metadata i := by
  change ((LocalWalkProgram.outgoing (state port.val).transport v)[(state port.val).transport.slot]?).map (fun j => (j,(state port.val).value j)) = some (i,d) at hm
  obtain ⟨j,hj,hpair⟩ := Option.map_eq_some_iff.mp hm
  have heq := Prod.mk.inj hpair
  obtain ⟨rfl,rfl⟩ := heq
  apply hvalues port.val j
  exact (LocalWalkProgram.mem_outgoing _ _ _).mp (List.mem_of_getElem? hj) |>.1

theorem slotRun_receipts (state : Global G (Frame Id Token Data)) (metadata : Token → Data)
    (hvalues : ∀ v i, i ∈ (state v).transport.resident → (state v).value i = metadata i)
    (hreceipts : ∀ v w i, (state v).received w i =
      if i ∈ (state v).transport.arrivals w then some (metadata i) else none)
    (t : ℕ) : ∀ v w i, (slotRun G state t v).received w i =
      if i ∈ (slotRun G state t v).transport.arrivals w then some (metadata i) else none := by
  induction t with
  | zero => exact hreceipts
  | succ t ih =>
    intro v
    apply update_receipts (view G v) (slotRun G state t v)
      (inbox G slotRound (slotRun G state t) v) metadata (ih v)
    apply outgoing_metadata G (slotRun G state t) metadata
    intro w i hi
    rw [slotRun_value]
    apply hvalues w i
    have ht := congrFun (slotRun_transport G state t) w
    rw [ht,LocalWalkProgram.slotRun_resident] at hi
    exact hi

theorem batch_metadata_arrived (B : ℕ) (state : Global G (Frame Id Token Data))
    (metadata : Token → Data)
    (hvalues : ∀ v i, i ∈ (state v).transport.resident → (state v).value i = metadata i)
    (v : Id) (i : Token)
    (hi : i ∈ LocalWalkProgram.arrived (view G v)
      (slotRun G (fun u => prepare B (view G u) (state u)) B v).transport) :
    (finish (view G v) (slotRun G (fun u => prepare B (view G u) (state u)) B v)).value i =
      metadata i := by
  apply finish_value_arrived _ _ metadata _ i hi
  exact slotRun_receipts G (fun u => prepare B (view G u) (state u)) metadata
    hvalues (fun _ _ _ => by simp [prepare,LocalWalkProgram.prepare]) B v

theorem iterate_eval (bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits))
    (state : Global G (Frame Id Token Data)) (B : ℕ)
    (choices : ((Program.exchange (Token × Data) bits encode slotRound).iterate B).Choices) :
    ((Program.exchange (Token × Data) bits encode slotRound).iterate B).eval G state choices =
      slotRun G state B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    change roundEval G slotRound
      (((Program.exchange (Token × Data) bits encode slotRound).iterate B).eval G state choices.1) = _
    rw [ih]
    rfl

theorem batch_eval (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits))
    (state : Global G (Frame Id Token Data)) (choices : (batch (Id := Id) B bits encode).Choices) :
    (batch (Id := Id) B bits encode).eval G state choices =
      fun v => finish (view G v) (slotRun G (fun u => prepare B (view G u) (state u)) B v) := by
  change (fun v => finish (view G v)
    ((((Program.exchange (Token × Data) bits encode slotRound).iterate B).eval G
      (fun u => prepare B (view G u) (state u)) choices.2.1) v)) = _
  rw [iterate_eval]

/-- Metadata initially known only at resident/visited vertices remains exact
at every actual local record. No globally available metadata is used by the code. -/
theorem batch_metadata_preserved (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits))
    (state : Global G (Frame Id Token Data)) (choices : (batch (Id := Id) B bits encode).Choices)
    (metadata : Token → Data)
    (hvalues : ∀ v i, i ∈ (state v).transport.resident ∨ i ∈ (state v).transport.seen →
      (state v).value i = metadata i) :
    ∀ v i, i ∈ ((batch (Id := Id) B bits encode).eval G state choices v).transport.resident ∨
      i ∈ ((batch (Id := Id) B bits encode).eval G state choices v).transport.seen →
      ((batch (Id := Id) B bits encode).eval G state choices v).value i = metadata i := by
  rw [batch_eval]
  intro v i hi
  let middle := slotRun G (fun u => prepare B (view G u) (state u)) B v
  have hresident : middle.transport.resident = (state v).transport.resident := by
    have ht := congrFun (slotRun_transport G (fun u => prepare B (view G u) (state u)) B) v
    change middle.transport = _ at ht
    rw [ht,LocalWalkProgram.slotRun_resident]
    rfl
  have hseen : middle.transport.seen = (state v).transport.seen := by
    have ht := congrFun (slotRun_transport G (fun u => prepare B (view G u) (state u)) B) v
    change middle.transport = _ at ht
    rw [ht,LocalWalkProgram.slotRun_seen]
    rfl
  by_cases harrived : i ∈ LocalWalkProgram.arrived (view G v) middle.transport
  · exact batch_metadata_arrived G B state metadata (fun v i hi => hvalues v i (Or.inl hi)) v i harrived
  · have hs := (LocalWalkProgram.firstSender_eq_none _ _ _).mpr harrived
    have hval : middle.value = (state v).value := slotRun_value G _ B v
    change (finish (view G v) middle).value i = _
    simp only [finish,hs,hval]
    apply hvalues v i
    change i ∈ (LocalWalkProgram.finish (view G v) middle.transport).resident ∨
      i ∈ (LocalWalkProgram.finish (view G v) middle.transport).seen at hi
    simp only [LocalWalkProgram.finish,mem_union,mem_filter,hresident,hseen] at hi
    rcases hi with ((⟨hir,_⟩ | hia) | (his | hia))
    · exact Or.inl hir
    · exact False.elim (harrived hia)
    · exact Or.inr his
    · exact False.elim (harrived hia)

end Interpretation

end Congest.LocalTaggedProgram
