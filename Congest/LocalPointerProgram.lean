import Congest.LocalTokenRefinement
import Congest.RouteExecution

/-! Capped pointer forwarding by actual local node instructions. -/

namespace Congest.LocalPointerProgram

open NetworkProgram NetworkProgram.Program LocalTokenRefinement Finset

universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

@[ext] structure Memory (Id Token : Type u) where
  pointer : Token → Option Id
  walk : LocalWalkProgram.Memory Id Token

abbrev Frame (Id Token : Type u) : View Id → Type u := fun _ => Memory Id Token

def select (_view : View Id) (memory : Memory Id Token) : Memory Id Token :=
  { memory with walk := { memory.walk with chosen := fun i =>
      if i ∈ memory.walk.resident then memory.pointer i else none } }

def body (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    Program Id (Frame Id Token) (Frame Id Token) :=
  (Program.local select).seq
    (focus (fun _ memory => memory.walk) (fun _ memory walk => { memory with walk := walk })
      (LocalWalkProgram.batch B bits encode))

def run (B bits T : ℕ) (encode : Token ↪ Fin (2^bits)) :
    Program Id (Frame Id Token) (Frame Id Token) := (body B bits encode).iterate T

theorem body_rounds (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (body (Id := Id) B bits encode).rounds = B := by
  simp [body,rounds,focus_rounds,LocalWalkProgram.batch_rounds]

theorem run_rounds (B bits T : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (run (Id := Id) B bits T encode).rounds = T*B := by
  rw [run,iterate_rounds,body_rounds]

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

def batchChoices (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (body (Id := Id) B bits encode).Choices) :
    (LocalWalkProgram.batch (Id := Id) B bits encode).Choices :=
  unframeChoices (Frame Id Token) (LocalWalkProgram.batch B bits encode) choices.2.2.1

theorem body_walk (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (Frame Id Token)) (choices : (body B bits encode).Choices) :
    (fun v => ((body B bits encode).eval G node choices v).walk) =
      (LocalWalkProgram.batch B bits encode).eval G
        (fun v => (select (view G v) (node v)).walk) (batchChoices B bits encode choices) := by
  simp only [body,eval_seq,eval_local,eval_focus]
  rfl

theorem body_pointer (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (Frame Id Token)) (choices : (body B bits encode).Choices) (v : Id) :
    ((body B bits encode).eval G node choices v).pointer = (node v).pointer := by
  simp only [body,eval_seq,eval_local,eval_focus]
  rfl

theorem run_pointer (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (Frame Id Token)) (choices : (run B bits T encode).Choices) (v : Id) :
    ((run B bits T encode).eval G node choices v).pointer = (node v).pointer := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change ((body B bits encode).eval G ((run B bits T encode).eval G node choices.1)
        choices.2 v).pointer = _
      rw [body_pointer]
      exact ih choices.1

/-- A concrete request tape is only a proof-side description. The program
itself reads the resident token's locally stored pointer at every step. -/
theorem run_core (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (request : WalkExecution.Tape Token Id) (start : Token → Option Id)
    (node : Global G (Frame Id Token))
    (hinitial : Core (WalkExecution.initial start) 0 (fun v => (node v).walk))
    (hgood : WalkExecution.Good B request T)
    (hlocal : WalkExecution.LocallyCoherent request start T)
    (hphysical : ∀ t < T, ∀ i u v, request t i = some (u,v) → G.Adj u v)
    (hpointers : ∀ t < T, ∀ v i,
      (if i ∈ (WalkExecution.capped B request start t).present.filter
          (fun j => (WalkExecution.capped B request start t).location j = some v)
        then (node v).pointer i else none) =
      (LocalWalkProgram.projection (WalkExecution.capped B request start t) request t v).chosen i) :
    ∀ t ≤ T, ∀ choices : (run (Id := Id) B bits t encode).Choices,
      Core (WalkExecution.capped B request start t) t
        (fun v => ((run B bits t encode).eval G node choices v).walk) := by
  intro t
  induction t with
  | zero => intro _ _; exact hinitial
  | succ t ih =>
      intro ht choices
      have hlt : t < T := by omega
      have hc := ih (by omega) choices.1
      let middle := (run B bits t encode).eval G node choices.1
      have hselected : Core (WalkExecution.capped B request start t) t
          (fun v => (select (view G v) (middle v)).walk) :=
        ⟨hc.resident,hc.seen,hc.previous,hc.users,hc.overflow,hc.round,hc.stamp⟩
      have hflag : (WalkExecution.capped B request start t).overflow = false := by
        apply (WalkExecution.capped_no_overflow_iff B request start t).mpr
        intro s hs e
        exact WalkExecution.queue_bound_of_good B request T hgood s (by omega) _ e
      have hchoice (v : Id) : (select (view G v) (middle v)).walk.chosen =
          (LocalWalkProgram.projection (WalkExecution.capped B request start t) request t v).chosen := by
        funext i
        change (if i ∈ (middle v).walk.resident then (middle v).pointer i else none) = _
        rw [hc.resident v,run_pointer]
        exact hpointers t hlt v i
      have hloc : ∀ i ∈ (WalkExecution.capped B request start t).present, ∀ u v,
          request t i = some (u,v) → (WalkExecution.capped B request start t).location i = some u := by
        intro i hi u v hr
        rw [WalkExecution.capped_survivor_location B request start t i hi]
        exact hlocal t hlt i u v hr
      change Core (WalkExecution.update B request t (WalkExecution.capped B request start t)
        (Capacity.cap B (WalkExecution.queues request t (WalkExecution.capped B request start t))))
          (t+1) (fun v => ((body B bits encode).eval G middle choices.2 v).walk)
      rw [body_walk]
      exact batch_core G B bits encode _ request t _ hselected hflag hchoice hloc
        (fun i _ u v hr => hphysical t hlt i u v hr)
        (fun e => WalkExecution.queue_bound_of_good B request T hgood t hlt _ e) _

noncomputable section

theorem path_pointer_choices (B T : ℕ) (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Id) (node : Global G (Frame Id Token))
    (hbound : ∀ e, (RouteExecution.edgeUsers active length position e).card ≤ B)
    (hpointer : ∀ i ∈ active, ∀ k ≤ length i,
      (node (position i k)).pointer i =
        if k < length i then some (position i (k+1)) else none)
    (t : ℕ) (ht : t < T) (v : Id) (i : Token) :
    (if i ∈ (WalkExecution.capped B (RouteExecution.tape active length position)
        (RouteExecution.start active position) t).present.filter (fun j =>
          (WalkExecution.capped B (RouteExecution.tape active length position)
            (RouteExecution.start active position) t).location j = some v)
      then (node v).pointer i else none) =
    (LocalWalkProgram.projection
      (WalkExecution.capped B (RouteExecution.tape active length position)
        (RouteExecution.start active position) t)
      (RouteExecution.tape active length position) t v).chosen i := by
  have hgood := RouteExecution.good_of_edgeUsers B active length position T hbound
  rw [WalkExecution.capped_eq_unlimited_of_good B _ _ T hgood t (Nat.le_of_lt ht),
    WalkExecution.unlimited_present]
  simp only [mem_filter,mem_univ,true_and,WalkExecution.unlimited_location]
  by_cases hi : i ∈ active
  · rw [RouteExecution.idealPosition_active active length position i hi t]
    by_cases htl : t < length i
    · rw [Nat.min_eq_left (Nat.le_of_lt htl)]
      by_cases hv : position i t = v
      · subst v
        simp [LocalWalkProgram.projection,RouteExecution.tape,hi,htl,
          hpointer i hi t (Nat.le_of_lt htl)]
      · simp [LocalWalkProgram.projection,RouteExecution.tape,hi,htl,hv]
    · have hle : length i ≤ t := Nat.le_of_not_gt htl
      rw [Nat.min_eq_right hle]
      by_cases hv : position i (length i) = v
      · subst v
        simp [LocalWalkProgram.projection,RouteExecution.tape,hi,htl,
          hpointer i hi (length i) le_rfl]
      · simp [LocalWalkProgram.projection,RouteExecution.tape,hi,htl,hv]
  · rw [RouteExecution.idealPosition_inactive active length position i hi t]
    simp [LocalWalkProgram.projection,RouteExecution.tape,hi]

/-- Stored route pointers are sufficient to execute all paths; a global
path oracle is absent from the program and used solely in this proof. -/
theorem run_paths (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (active : Finset Token) (length : Token → ℕ) (position : Token → ℕ → Id)
    (node : Global G (Frame Id Token))
    (hinitial : Core (WalkExecution.initial (RouteExecution.start active position)) 0
      (fun v => (node v).walk))
    (hbound : ∀ e, (RouteExecution.edgeUsers active length position e).card ≤ B)
    (hphysical : ∀ i ∈ active, ∀ k < length i, G.Adj (position i k) (position i (k+1)))
    (hpointer : ∀ i ∈ active, ∀ k ≤ length i,
      (node (position i k)).pointer i =
        if k < length i then some (position i (k+1)) else none)
    (choices : (run (Id := Id) B bits T encode).Choices) :
    Core (WalkExecution.capped B (RouteExecution.tape active length position)
      (RouteExecution.start active position) T) T
      (fun v => ((run B bits T encode).eval G node choices v).walk) := by
  apply run_core G B bits T encode _ _ node hinitial
    (RouteExecution.good_of_edgeUsers B active length position T hbound)
    (RouteExecution.locally_coherent active length position T) ?_
    (path_pointer_choices G B T active length position node hbound hpointer) T le_rfl choices
  intro t _ i u v hr
  unfold RouteExecution.tape at hr
  split_ifs at hr with h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  exact hphysical i h.1 t h.2

end

end Congest.LocalPointerProgram
