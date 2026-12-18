import Congest.NetworkProgram
import Congest.WalkExecution

/-!
# Graph-independent local capped token batches

This is executable node code in `NetworkProgram`: it reads only a node's
memory and neighbor identifiers. One batch takes exactly `B` exchanges;
exchange `j` sends the `j`th identifier in each locally sorted outgoing queue.
Incoming identifiers build immutable predecessor records. The graph appears
only in the interpreter and refinement proofs.
-/

namespace Congest.LocalWalkProgram

open NetworkProgram NetworkProgram.Program Finset

universe u
variable {Id Token : Type u} [LinearOrder Id] [LinearOrder Token]

structure Memory (Id Token : Type u) where
  resident : Finset Token
  chosen : Token → Option Id
  seen : Finset Token
  previous : Token → Option Id
  users : Id → Finset Token
  arrivals : Id → Finset Token
  overflow : Bool
  slot : ℕ
  round : ℕ
  stamp : Token → Option ℕ

abbrev Frame (Id Token : Type u) : View Id → Type u := fun _ => Memory Id Token

def outgoing (memory : Memory Id Token) (neighbor : Id) : List Token :=
  (memory.resident.filter (fun i => memory.chosen i = some neighbor)).sort (· ≤ ·)

@[simp] theorem mem_outgoing (memory : Memory Id Token) (neighbor : Id) (i : Token) :
    i ∈ outgoing memory neighbor ↔ i ∈ memory.resident ∧ memory.chosen i = some neighbor := by
  simp [outgoing]

def prepare (B : ℕ) (view : View Id) (memory : Memory Id Token) : Memory Id Token :=
  { memory with
    arrivals := fun _ => ∅
    slot := 0
    users := fun w => if w ∈ view.neighbors then memory.users w ∪ (outgoing memory w).toFinset
      else memory.users w
    overflow := memory.overflow || decide (∃ w ∈ view.neighbors, B < (outgoing memory w).length) }

def slotRound : LocalRound (Frame Id Token) (Frame Id Token) Token where
  send := fun _ memory port => (outgoing memory port.val)[memory.slot]?
  update := fun view memory inbox =>
    { memory with
      slot := memory.slot+1
      arrivals := fun w => if hw : w ∈ view.neighbors then
        match inbox ⟨w,hw⟩ with
        | none => memory.arrivals w
        | some i => insert i (memory.arrivals w)
        else memory.arrivals w }

def arrived (view : View Id) (memory : Memory Id Token) : Finset Token :=
  view.neighbors.biUnion memory.arrivals

def firstSender (view : View Id) (memory : Memory Id Token) (i : Token) : Option Id :=
  (view.neighbors.sort (· ≤ ·)).find? (fun w => i ∈ memory.arrivals w)

def finish (view : View Id) (memory : Memory Id Token) : Memory Id Token :=
  { memory with
    resident := memory.resident.filter (fun i => memory.chosen i = none) ∪ arrived view memory
    chosen := fun _ => none
    seen := memory.seen ∪ arrived view memory
    previous := fun i => if i ∈ memory.seen then memory.previous i else
      match firstSender view memory i with
      | none => memory.previous i
      | some w => some w
    users := fun w => memory.users w ∪ memory.arrivals w
    round := memory.round+1
    stamp := fun i => if i ∈ memory.seen then memory.stamp i else
      if i ∈ arrived view memory then some (memory.round+1) else memory.stamp i }

def batch (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    Program Id (Frame Id Token) (Frame Id Token) :=
  (Program.local (Id := Id) (prepare B)).seq
    (((Program.exchange Token bits encode slotRound).iterate B).seq (Program.local finish))

theorem batch_rounds [Fintype Id] (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (batch (Id := Id) B bits encode).rounds = B := by
  simp [batch,Program.rounds,Program.iterate_rounds]

theorem batch_bits [Fintype Id] (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (batch (Id := Id) B bits encode).maxBits ≤ bits := by
  simpa [batch,Program.maxBits] using
    Program.iterate_bits (.exchange Token bits encode slotRound) B

theorem previous_immutable (view : View Id) (memory : Memory Id Token)
    (i : Token) (hseen : i ∈ memory.seen) :
    (finish view memory).previous i = memory.previous i := by
  simp [finish,hseen]

theorem firstSender_eq_none (view : View Id) (memory : Memory Id Token) (i : Token) :
    firstSender view memory i = none ↔ i ∉ arrived view memory := by
  simp [firstSender,List.find?_eq_none,arrived]

theorem firstSender_eq_of_unique (view : View Id) (memory : Memory Id Token)
    (i : Token) (w : Id) (hw : w ∈ view.neighbors) (harrival : i ∈ memory.arrivals w)
    (hunique : ∀ u ∈ view.neighbors, i ∈ memory.arrivals u → u = w) :
    firstSender view memory i = some w := by
  cases hs : firstSender view memory i with
  | none =>
    have hn := (firstSender_eq_none view memory i).mp hs
    exact False.elim (hn (mem_biUnion.mpr ⟨w,hw,harrival⟩))
  | some u =>
    have hu : u ∈ view.neighbors := by
      simpa [firstSender] using List.mem_of_find?_eq_some hs
    have hi : i ∈ memory.arrivals u := by
      simpa [firstSender] using List.find?_some hs
    exact congrArg some (hunique u hu hi)

theorem slot_preserves_queue (view : View Id) (memory : Memory Id Token)
    (inbox : Port view → Option Token) (w : Id) :
    outgoing (slotRound.update view memory inbox) w = outgoing memory w := rfl

section Interpretation

variable [Fintype Id] [Fintype Token] (G : SimpleGraph Id) [DecidableRel G.Adj]

def slotRun (state : Global G (Frame Id Token)) : ℕ → Global G (Frame Id Token) :=
  Capacity.run (fun _ => roundEval G slotRound) state

theorem slotRun_resident (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).resident = (state v).resident := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem slotRun_chosen (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).chosen = (state v).chosen := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem slotRun_queue (state : Global G (Frame Id Token)) (t : ℕ) (v w : Id) :
    outgoing (slotRun G state t v) w = outgoing (state v) w := by
  simp only [outgoing,slotRun_resident,slotRun_chosen]

theorem slotRun_clock (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).slot = (state v).slot+t := by
  induction t with
  | zero => simp [slotRun,Capacity.run]
  | succ t ih =>
    change (slotRun G state t v).slot+1 = _
    rw [ih]
    omega

theorem slotRun_seen (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).seen = (state v).seen := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem slotRun_previous (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).previous = (state v).previous := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem slotRun_round (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).round = (state v).round := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem slotRun_stamp (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).stamp = (state v).stamp := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- Each port receives exactly the first `t` identifiers in the neighbor's
outgoing queue. This is the precise interpretation of `List.take` truncation. -/
theorem slotRun_arrivals (state : Global G (Frame Id Token))
    (hzero : ∀ v, (state v).slot = 0) (hempty : ∀ v w, (state v).arrivals w = ∅)
    (t : ℕ) (v w : Id) (hadj : G.Adj v w) :
    (slotRun G state t v).arrivals w = ((outgoing (state w) v).take t).toFinset := by
  induction t with
  | zero => simp [slotRun,Capacity.run,hempty]
  | succ t ih =>
    have hw : w ∈ (view G v).neighbors := mem_filter.mpr ⟨mem_univ _,hadj⟩
    change (if hh : w ∈ (view G v).neighbors then
        match inbox G slotRound (slotRun G state t) v ⟨w,hh⟩ with
        | none => (slotRun G state t v).arrivals w
        | some i => insert i ((slotRun G state t v).arrivals w)
        else (slotRun G state t v).arrivals w) = _
    rw [dif_pos hw]
    change (match (outgoing (slotRun G state t w) v)[(slotRun G state t w).slot]? with
      | none => (slotRun G state t v).arrivals w
      | some i => insert i ((slotRun G state t v).arrivals w)) = _
    rw [slotRun_queue,slotRun_clock,hzero,zero_add,ih,List.take_succ]
    cases hget : (outgoing (state w) v)[t]? <;> simp

theorem slotRun_arrivals_nonadj (state : Global G (Frame Id Token))
    (t : ℕ) (v w : Id) (hadj : ¬G.Adj v w) :
    (slotRun G state t v).arrivals w = (state v).arrivals w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hw : w ∉ (view G v).neighbors := by simp [view,hadj]
    change (if hh : w ∈ (view G v).neighbors then _ else _) = _
    rw [dif_neg hw]
    exact ih

theorem iterate_eval (bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (B : ℕ)
    (choices : ((Program.exchange Token bits encode slotRound).iterate B).Choices) :
    ((Program.exchange Token bits encode slotRound).iterate B).eval G state choices =
      slotRun G state B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    change roundEval G slotRound
      (((Program.exchange Token bits encode slotRound).iterate B).eval G state choices.1) = _
    rw [ih]
    rfl

/-- The program interpretation is a prepared local state, followed by the
explicit capped receive buffers, followed by local pointer finalization. -/
theorem batch_eval (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (choices : (batch (Id := Id) B bits encode).Choices) :
    (batch (Id := Id) B bits encode).eval G state choices =
      fun v => finish (view G v) (slotRun G (fun u => prepare B (view G u) (state u)) B v) := by
  change (fun v => finish (view G v)
    ((((Program.exchange Token bits encode slotRound).iterate B).eval G
      (fun u => prepare B (view G u) (state u)) choices.2.1) v)) = _
  rw [iterate_eval]

theorem batch_incoming (B : ℕ) (state : Global G (Frame Id Token)) (v w : Id)
    (hadj : G.Adj v w) :
    (slotRun G (fun u => prepare B (view G u) (state u)) B v).arrivals w =
      ((outgoing (state w) v).take B).toFinset := by
  exact slotRun_arrivals G _ (fun _ => rfl) (fun _ _ => rfl) B v w hadj

/-- Projection of a coupled global walk state into the memory actually held
by one node. The request tape occurs only in this refinement map. -/
def projection (state : WalkExecution.State Token Id) (request : WalkExecution.Tape Token Id)
    (t : ℕ) (v : Id) : Memory Id Token where
  resident := state.present.filter (fun i => state.location i = some v)
  chosen := fun i => match request t i with
    | none => none
    | some (u,w) => if u = v then some w else none
  seen := state.seen v
  previous := state.previous v
  users := fun w => state.users s(v,w)
  arrivals := fun _ => ∅
  overflow := state.overflow
  slot := 0
  round := t
  stamp := state.firstTime v

theorem projection_queue (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (u w : Id) :
    outgoing (projection state request t u) w = WalkExecution.queues request t state (u,w) := by
  unfold outgoing WalkExecution.queues
  congr 1
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨hi,hchoice⟩
    have hip := (mem_filter.mp hi).1
    cases hr : request t i with
    | none => simp [projection,hr] at hchoice
    | some d =>
      rcases d with ⟨a,b⟩
      by_cases hau : a = u
      · have hbw : b = w := by simpa [projection,hr,hau] using hchoice
        subst a b
        exact ⟨hip,rfl⟩
      · simp [projection,hr,hau] at hchoice
  · rintro ⟨hi,hr⟩
    refine ⟨mem_filter.mpr ⟨hi,hlocal i hi u w hr⟩,?_⟩
    simp [projection,hr]

theorem projected_arrivals (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v : Id) :
    arrived (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v) =
      WalkExecution.received request t state (Capacity.cap B (WalkExecution.queues request t state)) v := by
  ext i
  constructor
  · intro hi
    obtain ⟨w,hw,hiw⟩ := mem_biUnion.mp hi
    have hgraph : G.Adj v w := (mem_filter.mp hw).2
    rw [batch_incoming G B (fun u => projection state request t u) v w hgraph,
      projection_queue state request t hlocal w v] at hiw
    have hiTake := List.mem_toFinset.mp hiw
    have hqueue := (WalkExecution.mem_queues request t state (w,v) i).mp
      (List.mem_of_mem_take hiTake)
    exact mem_filter.mpr ⟨hqueue.1,⟨w,hqueue.2,hiTake⟩⟩
  · intro hi
    obtain ⟨hip,w,hr,hsent⟩ := mem_filter.mp hi
    have hgraph := (hphysical i hip w v hr).symm
    apply mem_biUnion.mpr
    refine ⟨w,mem_filter.mpr ⟨mem_univ _,hgraph⟩,?_⟩
    rw [batch_incoming G B (fun u => projection state request t u) v w hgraph,
      projection_queue state request t hlocal w v]
    exact List.mem_toFinset.mpr hsent

/-- Consequently the local capped exchanges create exactly the seen-ID sets
of the coupled walk transition, rather than an assumed abstract delivery. -/
theorem projected_seen (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v : Id) :
    (finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).seen =
      (WalkExecution.update B request t state
        (Capacity.cap B (WalkExecution.queues request t state))).seen v := by
  change _ ∪ _ = _ ∪ _
  rw [slotRun_seen,projected_arrivals G B state request t hlocal hphysical v]
  rfl

/-- The local phase-step clock stores exactly the first-arrival time; in
the ACK stage this is the path distance from its blue starting endpoint. -/
theorem projected_stamp (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v : Id) :
    (finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).stamp =
      (WalkExecution.update B request t state
        (Capacity.cap B (WalkExecution.queues request t state))).firstTime v := by
  funext i
  change (if i ∈ _ then _ else if i ∈ _ then _ else _) = _
  rw [slotRun_seen,slotRun_stamp,slotRun_round,
    projected_arrivals G B state request t hlocal hphysical v]
  rfl

theorem projected_firstSender (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v u : Id) (i : Token) (hi : i ∈ state.present) (hr : request t i = some (u,v))
    (hsent : i ∈ Capacity.cap B (WalkExecution.queues request t state) (u,v)) :
    firstSender (view G v)
      (slotRun G (fun a => prepare B (view G a) (projection state request t a)) B v) i = some u := by
  have hadj := (hphysical i hi u v hr).symm
  apply firstSender_eq_of_unique _ _ i u (mem_filter.mpr ⟨mem_univ _,hadj⟩)
  · rw [batch_incoming G B (fun a => projection state request t a) v u hadj,
      projection_queue state request t hlocal u v]
    exact List.mem_toFinset.mpr hsent
  · intro a ha hia
    have hadja : G.Adj v a := (mem_filter.mp ha).2
    rw [batch_incoming G B (fun x => projection state request t x) v a hadja,
      projection_queue state request t hlocal a v] at hia
    have hqueue := (WalkExecution.mem_queues request t state (a,v) i).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hia))
    exact (Prod.mk.inj (Option.some.inj (hqueue.2.symm.trans hr))).1

/-- The actual node program stores exactly the immutable predecessor field
used by the capped-walk refinement, including every rejected execution. -/
theorem projected_previous (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v : Id) (i : Token) :
    (finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).previous i =
      (WalkExecution.update B request t state
        (Capacity.cap B (WalkExecution.queues request t state))).previous v i := by
  classical
  let middle := slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v
  have hseen : middle.seen = state.seen v := slotRun_seen G _ B v
  have hprev : middle.previous = state.previous v := slotRun_previous G _ B v
  have hn (hnot : i ∉ WalkExecution.received request t state
      (Capacity.cap B (WalkExecution.queues request t state)) v) :
      firstSender (view G v) middle i = none := by
    apply (firstSender_eq_none _ _ _).mpr
    rw [projected_arrivals G B state request t hlocal hphysical v]
    exact hnot
  change (finish (view G v) middle).previous i = _
  by_cases hs : i ∈ state.seen v
  · simp [finish,hseen,hprev,WalkExecution.update,hs]
  · cases hr : request t i with
    | none =>
      have hn' : firstSender (view G v) middle i = none := hn (by
        simp [WalkExecution.received,hr])
      simp [finish,hseen,hprev,WalkExecution.update,hs,hr,hn']
    | some d =>
      rcases d with ⟨u,w⟩
      by_cases hdel : w = v ∧ i ∈ state.present ∧
          i ∈ Capacity.cap B (WalkExecution.queues request t state) (u,w)
      · obtain ⟨hwv,hip,hsent⟩ := hdel
        subst w
        have hf := projected_firstSender G B state request t hlocal hphysical v u i hip hr hsent
        change firstSender (view G v) middle i = some u at hf
        simp [finish,hseen,hprev,WalkExecution.update,hs,hr,hip,hsent,hf]
      · have hnot : i ∉ WalkExecution.received request t state
            (Capacity.cap B (WalkExecution.queues request t state)) v := by
          intro hrecv
          obtain ⟨hip,a,ha,hia⟩ := mem_filter.mp hrecv
          have heq := Prod.mk.inj (Option.some.inj (hr.symm.trans ha))
          obtain ⟨rfl,rfl⟩ := heq
          exact hdel ⟨rfl,hip,hia⟩
        simp [finish,hseen,hprev,WalkExecution.update,hs,hr,hdel,hn hnot]

/-- The node's resident-token set is exactly the surviving tokens whose
updated physical location is that node. -/
theorem projected_resident (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v : Id) :
    (finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).resident =
      ((WalkExecution.update B request t state
        (Capacity.cap B (WalkExecution.queues request t state))).present.filter fun i =>
          (WalkExecution.update B request t state
            (Capacity.cap B (WalkExecution.queues request t state))).location i = some v) := by
  classical
  change Finset.filter _ _ ∪ _ = _
  rw [slotRun_resident,slotRun_chosen,projected_arrivals G B state request t hlocal hphysical v]
  ext i
  cases hr : request t i with
  | none => simp [prepare,projection,hr,WalkExecution.update,WalkExecution.received]
  | some d =>
    rcases d with ⟨a,b⟩
    by_cases hip : i ∈ state.present
    · have hloc := hlocal i hip a b hr
      by_cases hav : a = v <;> by_cases hbv : b = v <;>
        simp [prepare,projection,hr,hip,hloc,hav,hbv,WalkExecution.update,WalkExecution.received]
    · simp [prepare,projection,hr,hip,WalkExecution.update,WalkExecution.received]

theorem slotRun_users (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).users = (state v).users := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem slotRun_overflow (state : Global G (Frame Id Token)) (t : ℕ) (v : Id) :
    (slotRun G state t v).overflow = (state v).overflow := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- The endpoint's edge counter contains its outgoing requested IDs and all
incoming delivered IDs. The overflow flag records any omitted outgoing IDs. -/
theorem batch_users (B : ℕ) (state : Global G (Frame Id Token)) (v w : Id)
    (hadj : G.Adj v w) :
    (finish (view G v) (slotRun G (fun u => prepare B (view G u) (state u)) B v)).users w =
      (state v).users w ∪ (outgoing (state v) w).toFinset ∪
        ((outgoing (state w) v).take B).toFinset := by
  have hw : w ∈ (view G v).neighbors := mem_filter.mpr ⟨mem_univ _,hadj⟩
  change _ ∪ _ = _
  rw [slotRun_users,batch_incoming G B state v w hadj]
  simp only [prepare,if_pos hw]

theorem batch_overflow (B : ℕ) (state : Global G (Frame Id Token)) (v : Id) :
    (finish (view G v) (slotRun G (fun u => prepare B (view G u) (state u)) B v)).overflow =
      ((state v).overflow || decide (∃ w ∈ (view G v).neighbors, B < (outgoing (state v) w).length)) := by
  exact slotRun_overflow G (fun u => prepare B (view G u) (state u)) B v

/-- When the batch fits, both endpoints' local edge-ID sets equal the
undirected counter in the coupled walk. They can therefore compute the same
serialization rank from locally installed token identifiers. -/
theorem projected_users_of_fits (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hfits : ∀ d, (WalkExecution.queues request t state d).length ≤ B)
    (v w : Id) (hadj : G.Adj v w) :
    (finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).users w =
      (WalkExecution.update B request t state
        (Capacity.cap B (WalkExecution.queues request t state))).users s(v,w) := by
  rw [batch_users G B (fun u => projection state request t u) v w hadj,
    projection_queue state request t hlocal v w,projection_queue state request t hlocal w v,
    List.take_of_length_le (hfits (w,v))]
  ext i
  simp only [projection,WalkExecution.update,WalkExecution.requested,mem_union,mem_filter,
    List.mem_toFinset,WalkExecution.mem_queues]
  constructor
  · rintro ((hold | ⟨hip,hr⟩) | ⟨hip,hr⟩)
    · exact Or.inl hold
    · exact Or.inr ⟨hip,(v,w),hr,rfl⟩
    · exact Or.inr ⟨hip,(w,v),hr,Sym2.eq_swap⟩
  · rintro (hold | ⟨hip,d,hr,he⟩)
    · exact Or.inl (Or.inl hold)
    · rcases d with ⟨a,b⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl (Or.inr ⟨hip,hr⟩)
      · exact Or.inr ⟨hip,hr⟩

theorem queue_eq_nil_of_nonadj (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v w : Id) (hadj : ¬G.Adj v w) : WalkExecution.queues request t state (v,w) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hip,hr⟩ := (WalkExecution.mem_queues request t state (v,w) i).mp hi
  exact hadj (hphysical i hip v w hr)

/-- Aggregating the actual local overflow flags detects exactly a truncated
directed queue. This supplies the check used before ACK/finalization. -/
theorem projected_no_overflow_iff (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ) (hprevious : state.overflow = false)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w) :
    (∀ v, (finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).overflow = false) ↔
      ∀ d, (WalkExecution.queues request t state d).length ≤ B := by
  constructor
  · intro h d
    rcases d with ⟨v,w⟩
    by_cases hadj : G.Adj v w
    · have hv := h v
      rw [batch_overflow] at hv
      change (state.overflow || decide (∃ u ∈ (view G v).neighbors,
        B < (outgoing (projection state request t v) u).length)) = false at hv
      rw [hprevious,Bool.false_or,decide_eq_false_iff_not] at hv
      apply Nat.le_of_not_gt
      intro hbad
      apply hv
      refine ⟨w,mem_filter.mpr ⟨mem_univ _,hadj⟩,?_⟩
      simpa only [projection_queue state request t hlocal v w] using hbad
    · simp [queue_eq_nil_of_nonadj G state request t hphysical v w hadj]
  · intro h v
    rw [batch_overflow]
    change (state.overflow || decide (∃ u ∈ (view G v).neighbors,
      B < (outgoing (projection state request t v) u).length)) = false
    rw [hprevious,Bool.false_or,decide_eq_false_iff_not]
    rintro ⟨w,_,hbad⟩
    rw [projection_queue state request t hlocal v w] at hbad
    exact (Nat.not_lt_of_ge (h (v,w))) hbad

end Interpretation

end Congest.LocalWalkProgram
