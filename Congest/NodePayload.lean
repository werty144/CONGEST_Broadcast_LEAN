import Congest.NetworkProgram
import Congest.DeliveryNetwork
import Congest.Counters

/-!
# Payload delivery by actual node-local buffers

Installed route records contain only an edge slot, distance from the blue
endpoint, and the origin's residue/count assignment. A node selects its
scheduled packet from its own records and sends a value only from its own
buffer. Receivers store the packet identifier and its unchanged value.
The graph and the mathematical transmission schedule occur only in the
refinement proof, never in the local program.
-/

namespace Congest.NodePayload

open NetworkProgram
universe u

structure Record where
  token : ℕ
  slot : ℕ
  hop : ℕ
  residue : ℕ
  count : ℕ
  deriving DecidableEq

abbrev Value (bits : ℕ) := Fin (2^bits)
abbrev Message (k bits : ℕ) := Fin k × Value bits

structure Frame (k bits : ℕ) (P : Type u) where
  records : P → List Record
  cap : ℕ
  clock : ℕ
  known : Fin k → Option (Value bits)

def Scheduled {k bits : ℕ} {P : Type u} (f : Frame k bits P) (port : P)
    (packet : Fin k) : Prop :=
  ∃ record ∈ f.records port,
    packet.val % record.count = record.residue ∧
    f.clock = Pipeline.sendRound f.cap record.slot (packet.val / record.count) record.hop

instance {k bits : ℕ} {P : Type u} (f : Frame k bits P) (port : P) (packet : Fin k) :
    Decidable (Scheduled f port packet) := by
  unfold Scheduled
  infer_instance

def pending {k bits : ℕ} {P : Type u} (f : Frame k bits P) (port : P) : Finset (Fin k) :=
  Finset.univ.filter (fun p => Scheduled f port p ∧ f.known p ≠ none)

def send {k bits : ℕ} {P : Type u} (f : Frame k bits P) (port : P) : Option (Message k bits) :=
  if h : (pending f port).Nonempty then
    let p := (pending f port).min' h
    (f.known p).map (fun value => (p,value))
  else none

theorem send_sound {k bits : ℕ} {P : Type u} (f : Frame k bits P) (port : P)
    (packet : Fin k) (value : Value bits) (h : send f port = some (packet,value)) :
    Scheduled f port packet ∧ f.known packet = some value := by
  unfold send at h
  split_ifs at h with hp
  · obtain ⟨v,hv,heq⟩ := Option.map_eq_some_iff.mp h
    have hpacket : (pending f port).min' hp = packet := congrArg Prod.fst heq
    have hvalue : v = value := congrArg Prod.snd heq
    have hm := (Finset.mem_filter.mp ((pending f port).min'_mem hp)).2
    rw [hpacket] at hm hv
    exact ⟨hm.1, hvalue ▸ hv⟩

theorem send_complete {k bits : ℕ} {P : Type u} (f : Frame k bits P) (port : P)
    (hunique : ∀ p q, Scheduled f port p → Scheduled f port q → p = q)
    (packet : Fin k) (value : Value bits) (hs : Scheduled f port packet)
    (hk : f.known packet = some value) : send f port = some (packet,value) := by
  have hm : packet ∈ pending f port := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hs,by rw [hk]; simp⟩
  have hne : (pending f port).Nonempty := ⟨packet,hm⟩
  have hmin : (pending f port).min' hne = packet :=
    hunique _ _ (Finset.mem_filter.mp ((pending f port).min'_mem hne)).2.1 hs
  simp only [send,dif_pos hne,hmin,hk,Option.map_some]

abbrev NodeState (Id : Type u) (k bits : ℕ) (view : View Id) := Frame k bits (Port view)

variable {Id : Type u} [LinearOrder Id]

def incoming (view : View Id) {k bits : ℕ} (inbox : Port view → Option (Message k bits))
    (packet : Fin k) : Finset (Port view) :=
  Finset.univ.filter (fun p => ∃ value, inbox p = some (packet,value))

def receive (view : View Id) {k bits : ℕ} (f : NodeState Id k bits view)
    (inbox : Port view → Option (Message k bits)) (packet : Fin k) : Option (Value bits) :=
  match f.known packet with
  | some value => some value
  | none => if h : (incoming view inbox packet).Nonempty then
      (inbox ((incoming view inbox packet).min' h)).map Prod.snd
    else none

theorem receive_some {view : View Id} {k bits : ℕ} (f : NodeState Id k bits view)
    (inbox : Port view → Option (Message k bits)) (packet : Fin k) (value : Value bits)
    (h : receive view f inbox packet = some value) :
    f.known packet = some value ∨ ∃ port, inbox port = some (packet,value) := by
  unfold receive at h
  cases hk : f.known packet with
  | some old =>
      rw [hk] at h
      have heq : old = value := Option.some.inj h
      exact Or.inl (congrArg some heq)
  | none =>
      rw [hk] at h
      split_ifs at h with hi
      · have hm := (Finset.mem_filter.mp ((incoming view inbox packet).min'_mem hi)).2
        obtain ⟨v,hv⟩ := hm
        rw [hv] at h
        have heq : v = value := Option.some.inj h
        exact Or.inr ⟨_,heq ▸ hv⟩

theorem receive_nonempty {view : View Id} {k bits : ℕ} (f : NodeState Id k bits view)
    (inbox : Port view → Option (Message k bits)) (packet : Fin k) :
    receive view f inbox packet ≠ none ↔
      f.known packet ≠ none ∨ ∃ port value, inbox port = some (packet,value) := by
  constructor
  · intro h
    obtain ⟨value,hvalue⟩ := Option.ne_none_iff_exists'.mp h
    rcases receive_some f inbox packet value hvalue with hs | ⟨port,hs⟩
    · exact Or.inl (by rw [hs]; simp)
    · exact Or.inr ⟨port,value,hs⟩
  · intro h
    unfold receive
    cases hk : f.known packet with
    | some value => simp
    | none =>
        obtain ⟨port,value,hport⟩ : ∃ port value, inbox port = some (packet,value) := by
          rcases h with hh | hh
          · exact False.elim (hh hk)
          · exact hh
        have hne : (incoming view inbox packet).Nonempty :=
          ⟨port,Finset.mem_filter.mpr ⟨Finset.mem_univ _,value,hport⟩⟩
        rw [dif_pos hne]
        obtain ⟨v,hv⟩ := (Finset.mem_filter.mp ((incoming view inbox packet).min'_mem hne)).2
        simp only [hv,Option.map_some,ne_eq,Option.some_ne_none,not_false_eq_true]

def round (k bits : ℕ) : LocalRound (NodeState Id k bits) (NodeState Id k bits)
    (ULift.{u} (Message k bits)) where
  send _ f port := (send f port).map ULift.up
  update view f inbox :=
    { f with
      clock := f.clock+1
      known := receive view f (fun p => (inbox p).map ULift.down) }

def messageEncoding (k bits : ℕ) : Message k bits ↪ Fin (2^(Nat.clog 2 k+bits)) := by
  let e : Fin k ↪ Fin (2^(Nat.clog 2 k)) :=
    ⟨Fin.castLE (Nat.le_pow_clog (by decide : 1 < 2) k),
      Fin.castLE_injective (Nat.le_pow_clog (by decide : 1 < 2) k)⟩
  exact (e.prodMap (Function.Embedding.refl _)).trans
    (finProdFinEquiv.trans (finCongr (pow_add 2 (Nat.clog 2 k) bits).symm)).toEmbedding

def program (k bits : ℕ) : Program Id (NodeState Id k bits) (NodeState Id k bits) :=
  .exchange (ULift.{u} (Message k bits)) (Nat.clog 2 k+bits)
    (Equiv.ulift.toEmbedding.trans (messageEncoding k bits)) (round k bits)

def run (k bits duration : ℕ) : Program Id (NodeState Id k bits) (NodeState Id k bits) :=
  (program k bits).iterate duration

variable [Fintype Id]

theorem run_rounds (k bits duration : ℕ) : (run (Id := Id) k bits duration).rounds = duration := by
  simp only [run,Program.iterate_rounds,program,Program.rounds,Nat.mul_one]

theorem run_bits (k bits duration : ℕ) :
    (run (Id := Id) k bits duration).maxBits ≤ Nat.clog 2 k+bits :=
  Program.iterate_bits _ _

variable (G : SimpleGraph Id) [DecidableRel G.Adj] {k bits : ℕ}

def bufferInbox (state : Program.Global G (NodeState Id k bits)) (v : Id) :
    Port (Program.view G v) → Option (Message k bits) :=
  fun w => send (state w.val) (Program.reversePort G v w)

theorem round_known (state : Program.Global G (NodeState Id k bits)) (v : Id) :
    (Program.roundEval G (round k bits) state v).known =
      receive (Program.view G v) (state v) (bufferInbox G state v) := by
  have hm : (fun p : Port (Program.view G v) =>
      ((send (state p.val) (Program.reversePort G v p)).map ULift.up).map ULift.down) =
      bufferInbox G state v := by
    funext p
    unfold bufferInbox
    cases send (state p.val) (Program.reversePort G v p) <;> rfl
  exact congrArg (receive (Program.view G v) (state v)) hm

def Known (state : Program.Global G (NodeState Id k bits)) : Set (Id × Fin k) :=
  {vp | (state vp.1).known vp.2 ≠ none}

def Correct (state : Program.Global G (NodeState Id k bits)) (payload : Fin k → Value bits) : Prop :=
  ∀ v packet value, (state v).known packet = some value → value = payload packet

theorem round_correct (state : Program.Global G (NodeState Id k bits))
    (payload : Fin k → Value bits) (h : Correct G state payload) :
    Correct G (Program.roundEval G (round k bits) state) payload := by
  intro v packet value hv
  rw [round_known] at hv
  rcases receive_some (state v) (bufferInbox G state v) packet value hv with hs | ⟨port,hs⟩
  · exact h v packet value hs
  · exact h port.val packet value
      (send_sound (state port.val) (Program.reversePort G v port) packet value hs).2

/-- Refinement to the causal packet semantics. The representation premise
is about locally installed records; no schedule is supplied to the code. -/
theorem round_knowledge (state : Program.Global G (NodeState Id k bits))
    (messages : Set (Id × Id × Fin k))
    (hphysical : ∀ u v p, (u,v,p) ∈ messages → G.Adj u v)
    (hcapacity : ∀ u v p q, (u,v,p) ∈ messages → (u,v,q) ∈ messages → p = q)
    (hrecords : ∀ v (port : Port (Program.view G v)) p,
      Scheduled (state v) port p ↔ (v,port.val,p) ∈ messages) :
    Known G (Program.roundEval G (round k bits) state) =
      Known G state ∪ {vp | ∃ u, (u,vp.1,vp.2) ∈ messages ∧ (u,vp.2) ∈ Known G state} := by
  ext ⟨v,p⟩
  change (Program.roundEval G (round k bits) state v).known p ≠ none ↔ _
  rw [round_known,receive_nonempty]
  constructor
  · rintro (hold | ⟨port,value,hrecv⟩)
    · exact Or.inl hold
    · obtain ⟨hs,hk⟩ := send_sound (state port.val) (Program.reversePort G v port) p value hrecv
      exact Or.inr ⟨port.val,(hrecords _ _ _).mp hs,by
        change (state port.val).known p ≠ none
        rw [hk]
        simp⟩
  · rintro (hold | ⟨u,hm,hk⟩)
    · exact Or.inl hold
    · let port : Port (Program.view G v) :=
        ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.symm (hphysical u v p hm)⟩⟩
      obtain ⟨value,hvalue⟩ := Option.ne_none_iff_exists'.mp hk
      refine Or.inr ⟨port,value,?_⟩
      apply send_complete (state u) (Program.reversePort G v port)
      · intro p q hp hq
        exact hcapacity _ _ p q ((hrecords _ _ _).mp hp) ((hrecords _ _ _).mp hq)
      · exact (hrecords _ _ _).mpr hm
      · exact hvalue

/-- Keeping the same installed records advances their local clock exactly
once per exchange. This is used to iterate the refinement theorem. -/
theorem round_clock (state : Program.Global G (NodeState Id k bits)) (v : Id) :
    (Program.roundEval G (round k bits) state v).clock = (state v).clock+1 := rfl

theorem round_records (state : Program.Global G (NodeState Id k bits)) (v : Id) :
    (Program.roundEval G (round k bits) state v).records = (state v).records := rfl

theorem round_cap (state : Program.Global G (NodeState Id k bits)) (v : Id) :
    (Program.roundEval G (round k bits) state v).cap = (state v).cap := rfl

def execution (initial : Program.Global G (NodeState Id k bits)) : ℕ →
    Program.Global G (NodeState Id k bits)
  | 0 => initial
  | t+1 => Program.roundEval G (round k bits) (execution initial t)

def atTime (initial : Program.Global G (NodeState Id k bits)) (t : ℕ) :
    Program.Global G (NodeState Id k bits) :=
  fun v => {initial v with clock := t}

def RecordsFor (initial : Program.Global G (NodeState Id k bits))
    (messages : ℕ → Set (Id × Id × Fin k)) : Prop :=
  ∀ t v (port : Port (Program.view G v)) p,
    Scheduled (atTime G initial t v) port p ↔ (v,port.val,p) ∈ messages t

theorem execution_clock (initial : Program.Global G (NodeState Id k bits))
    (hzero : ∀ v, (initial v).clock = 0) (t : ℕ) (v : Id) :
    (execution G initial t v).clock = t := by
  induction t with
  | zero => exact hzero v
  | succ t ih => exact congrArg (·+1) ih

theorem execution_records (initial : Program.Global G (NodeState Id k bits)) (t : ℕ) (v : Id) :
    (execution G initial t v).records = (initial v).records := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem execution_cap (initial : Program.Global G (NodeState Id k bits)) (t : ℕ) (v : Id) :
    (execution G initial t v).cap = (initial v).cap := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem execution_scheduled (initial : Program.Global G (NodeState Id k bits))
    (hzero : ∀ v, (initial v).clock = 0) (t : ℕ) (v : Id)
    (port : Port (Program.view G v)) (p : Fin k) :
    Scheduled (execution G initial t v) port p ↔ Scheduled (atTime G initial t v) port p := by
  unfold Scheduled atTime
  rw [execution_clock G initial hzero,execution_records,execution_cap]

theorem execution_correct (initial : Program.Global G (NodeState Id k bits))
    (payload : Fin k → Value bits) (hcorrect : Correct G initial payload) (t : ℕ) :
    Correct G (execution G initial t) payload := by
  induction t with
  | zero => exact hcorrect
  | succ t ih => exact round_correct G _ payload ih

theorem round_keeps (state : Program.Global G (NodeState Id k bits)) (v : Id)
    (packet : Fin k) (value : Value bits) (hknown : (state v).known packet = some value) :
    (Program.roundEval G (round k bits) state v).known packet = some value := by
  rw [round_known]
  simp only [receive,hknown]

theorem execution_keeps (initial : Program.Global G (NodeState Id k bits)) (t : ℕ) (v : Id)
    (packet : Fin k) (value : Value bits) (hknown : (initial v).known packet = some value) :
    (execution G initial t v).known packet = some value := by
  induction t with
  | zero => exact hknown
  | succ t ih => exact round_keeps G _ v packet value ih

theorem execution_knowledge (initial : Program.Global G (NodeState Id k bits))
    (hzero : ∀ v, (initial v).clock = 0) (messages : ℕ → Set (Id × Id × Fin k))
    (hphysical : ∀ t u v p, (u,v,p) ∈ messages t → G.Adj u v)
    (hcapacity : ∀ t u v p q, (u,v,p) ∈ messages t → (u,v,q) ∈ messages t → p = q)
    (hrecords : RecordsFor G initial messages) (t : ℕ) :
    Known G (execution G initial t) = Communication.knowledge (Known G initial) messages t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change Known G (Program.roundEval G (round k bits) (execution G initial t)) = _
      rw [round_knowledge G _ (messages t) (hphysical t) (hcapacity t)
        (fun v port p => (execution_scheduled G initial hzero t v port p).trans
          (hrecords t v port p)),ih]
      rfl

theorem run_refines (initial : Program.Global G (NodeState Id k bits)) (duration : ℕ)
    (choices : (run (Id := Id) k bits duration).Choices) :
    (run k bits duration).eval G initial choices = execution G initial duration := by
  induction duration with
  | zero => rfl
  | succ t ih =>
      change Program.roundEval G (round k bits)
        ((run k bits t).eval G initial choices.1) = execution G initial (t+1)
      rw [ih]
      rfl

/-- Payload values, as well as packet indices, are delivered correctly by
the uniform exchange program once the installed-route representation and
the already proved causal schedule are supplied. -/
theorem run_delivers (initial : Program.Global G (NodeState Id k bits))
    (payload : Fin k → Value bits) (hcorrect : Correct G initial payload)
    (hzero : ∀ v, (initial v).clock = 0) (messages : ℕ → Set (Id × Id × Fin k))
    (hphysical : ∀ t u v p, (u,v,p) ∈ messages t → G.Adj u v)
    (hcapacity : ∀ t u v p q, (u,v,p) ∈ messages t → (u,v,q) ∈ messages t → p = q)
    (hrecords : RecordsFor G initial messages) (duration : ℕ)
    (hcomplete : Hierarchy.AllKnown Set.univ Set.univ
      (Communication.knowledge (Known G initial) messages duration))
    (choices : (run (Id := Id) k bits duration).Choices) :
    ∀ v packet, ((run k bits duration).eval G initial choices v).known packet =
      some (payload packet) := by
  rw [run_refines]
  intro v packet
  have hm := hcomplete v (Set.mem_univ _) packet (Set.mem_univ _)
  rw [← execution_knowledge G initial hzero messages hphysical hcapacity hrecords duration] at hm
  obtain ⟨value,hvalue⟩ := Option.ne_none_iff_exists'.mp hm
  have hc := execution_correct G initial payload hcorrect duration v packet value hvalue
  exact hc ▸ hvalue

end Congest.NodePayload
