import Congest.LocalTokenRefinement

/-!
# Complete refinement of actual local random walks

The reference state is reconstructed from the real program's complete finite
choice tree. It is never available to node code. A local overflow check is
proved equivalent to ideal queue bounds; the final distinct-ID check is
therefore precisely the congestion event in the independent-trace analysis.
-/

namespace Congest.LocalTokenRun

open NetworkProgram NetworkProgram.Program LocalTokenRandom LocalTokenRefinement Finset

noncomputable section
universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

structure Reference (Id Token : Type u) where
  position : Token → Option Id
  state : WalkExecution.State Token Id

def reference (blue : Id → Bool) (initial : Token → Option Id)
    (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (T : ℕ) → (LocalTokenRandom.run (Id := Id) B bits T encode).Choices → Reference Id Token
  | 0, _ => ⟨initial,WalkExecution.initial initial⟩
  | T+1, choices =>
      let past := reference blue initial B bits encode T choices.1
      let samples := LocalTokenRandom.coins B bits encode choices.2
      ⟨LocalTokenRandom.next blue past.position samples,
        advance B T blue past.state past.position samples⟩

def tape (blue : Id → Bool) (initial : Token → Option Id)
    (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (T : ℕ) → (LocalTokenRandom.run (Id := Id) B bits T encode).Choices → WalkExecution.Tape Token Id
  | 0, _ => fun _ _ => none
  | T+1, choices => fun t =>
      if t < T then tape blue initial B bits encode T choices.1 t
      else if t = T then
        stepRequest blue (reference blue initial B bits encode T choices.1).position
          (LocalTokenRandom.coins B bits encode choices.2)
      else fun _ => none

theorem tape_prefix (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits (T+1) encode).Choices) (t : ℕ) (ht : t < T) :
    tape blue initial B bits encode (T+1) choices t =
      tape blue initial B bits encode T choices.1 t := by
  simp only [tape,if_pos ht]

theorem tape_last (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits (T+1) encode).Choices) :
    tape blue initial B bits encode (T+1) choices T =
      stepRequest blue (reference blue initial B bits encode T choices.1).position
        (LocalTokenRandom.coins B bits encode choices.2) := by
  simp only [tape,lt_self_iff_false,if_false,if_true]

theorem reference_position (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices) :
    (reference blue initial B bits encode T choices).position =
      LocalTokenRandom.ghost blue initial B bits encode T choices (Fin.last T) := by
  induction T with
  | zero => rfl
  | succ T ih =>
      simp only [reference,LocalTokenRandom.ghost,Fin.snoc_last]
      rw [ih]

theorem reference_present (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices) :
    (reference blue initial B bits encode T choices).state.present = univ := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [reference,advance_present]
      exact ih choices.1

theorem unlimited_step_congr (B : ℕ) (first second : WalkExecution.Tape Token Id)
    (t : ℕ) (state : WalkExecution.State Token Id) (heq : first t = second t) :
    Capacity.unlimitedStep (WalkExecution.queues first) (WalkExecution.update B first) t state =
      Capacity.unlimitedStep (WalkExecution.queues second) (WalkExecution.update B second) t state := by
  classical
  unfold Capacity.unlimitedStep WalkExecution.update WalkExecution.queues
    WalkExecution.requested WalkExecution.received
  simp_rw [heq]

theorem unlimited_congr (B : ℕ) (first second : WalkExecution.Tape Token Id)
    (initial : Token → Option Id) (T : ℕ) (heq : ∀ t < T, first t = second t) :
    WalkExecution.unlimited B first initial T = WalkExecution.unlimited B second initial T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change Capacity.unlimitedStep _ _ T (WalkExecution.unlimited B first initial T) =
        Capacity.unlimitedStep _ _ T (WalkExecution.unlimited B second initial T)
      rw [ih (fun t ht => heq t (by omega))]
      exact unlimited_step_congr B first second T _ (heq T (by omega))

theorem reference_unlimited (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices) :
    (reference blue initial B bits encode T choices).state =
      WalkExecution.unlimited B (tape blue initial B bits encode T choices) initial T := by
  induction T with
  | zero => rfl
  | succ T ih =>
      have hp := unlimited_congr B (tape blue initial B bits encode (T+1) choices)
        (tape blue initial B bits encode T choices.1) initial T
        (fun t ht => tape_prefix blue initial B bits T encode choices t ht)
      change advance B T blue (reference blue initial B bits encode T choices.1).state
        (reference blue initial B bits encode T choices.1).position
        (LocalTokenRandom.coins B bits encode choices.2) =
        Capacity.unlimitedStep _ _ T
          (WalkExecution.unlimited B (tape blue initial B bits encode (T+1) choices) initial T)
      rw [hp,← ih choices.1]
      exact unlimited_step_congr B _ _ T _ (tape_last blue initial B bits T encode choices).symm

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

def Physical (request : WalkExecution.Tape Token Id) (T : ℕ) : Prop :=
  ∀ t < T, ∀ i u v, request t i = some (u,v) → G.Adj u v

theorem physical_prefix (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits (T+1) encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode (T+1) choices) (T+1)) :
    Physical G (tape blue initial B bits encode T choices.1) T := by
  intro t ht i u v hr
  apply hphysical t (by omega) i u v
  simpa only [tape_prefix blue initial B bits T encode choices t ht] using hr

theorem physical_last (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits (T+1) encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode (T+1) choices) (T+1)) :
    ∀ i u v, stepRequest blue (reference blue initial B bits encode T choices.1).position
      (LocalTokenRandom.coins B bits encode choices.2) i = some (u,v) → G.Adj u v := by
  intro i u v hr
  apply hphysical T (by omega) i u v
  simpa only [tape_last blue initial B bits T encode choices] using hr

theorem initial_aligned (initial : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hstop : ∀ v, (node v).stopped = ∅) :
    Aligned G (WalkExecution.initial initial) initial node := by
  constructor
  · intro i v hi
    exact hi
  · intro v i hi
    rw [hstop] at hi
    exact (notMem_empty i hi).elim
  · intro v i hloc hdead
    change initial i = some v at hloc
    rw [hdead] at hloc
    cases hloc

/-- On every actual execution whose local flags are clear, its stable node
state equals the reconstructed unlimited walk state. No probability or good
event is assumed in this implication. -/
theorem run_refines_of_pass (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅) (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode T choices) T)
    (hpass : ∀ v, ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk.overflow = false) :
    Core (reference blue initial B bits encode T choices).state T
      (fun v => ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk) ∧
    Aligned G (reference blue initial B bits encode T choices).state
      (reference blue initial B bits encode T choices).position
      ((LocalTokenRandom.run B bits T encode).eval G node choices) ∧
    (reference blue initial B bits encode T choices).state.overflow = false := by
  induction T with
  | zero => exact ⟨hinit,initial_aligned G initial node hstop,rfl⟩
  | succ T ih =>
      let past := (LocalTokenRandom.run B bits T encode).eval G node choices.1
      let ref := reference blue initial B bits encode T choices.1
      have hpass' : ∀ v, (past v).walk.overflow = false := by
        intro v
        exact body_flag_persistent G B bits encode past choices.2 v (hpass v)
      obtain ⟨hc,ha,hf⟩ := ih choices.1
        (physical_prefix G blue initial B bits T encode choices hphysical) hpass'
      have hb : ∀ v, (past v).blue = blue v := fun v =>
        (run_blue G B bits T encode node choices.1 v).trans (hblue v)
      have hpresent := reference_present blue initial B bits T encode choices.1
      have hphys := physical_last G blue initial B bits T encode choices hphysical
      have hfits := (body_flag G B bits T encode blue ref.state ref.position past
        hc ha hpresent hf hb choices.2 hphys).mp hpass
      exact ⟨body_core G B bits T encode blue ref.state ref.position past
          hc ha hpresent hf hb choices.2 hphys hfits,
        body_aligned G B bits T encode blue ref.state ref.position past hc ha hpresent hb choices.2,
        advance_no_overflow B T blue ref.state ref.position
          (LocalTokenRandom.coins B bits encode choices.2) hf hfits⟩

theorem good_prefix (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits (T+1) encode).Choices)
    (hgood : WalkExecution.Good B (tape blue initial B bits encode (T+1) choices) (T+1)) :
    WalkExecution.Good B (tape blue initial B bits encode T choices.1) T := by
  intro e
  apply le_trans (card_le_card ?_) (hgood e)
  intro i hi
  obtain ⟨t,ht,d,hr,he⟩ := (WalkExecution.mem_crossers _ _ _ _).mp hi
  apply (WalkExecution.mem_crossers _ _ _ _).mpr
  refine ⟨t,by omega,d,?_,he⟩
  simpa only [tape_prefix blue initial B bits T encode choices t ht] using hr

/-- Every ideal congestion-good trace is realized exactly by the actual
local program; all local overflow flags remain clear. -/
theorem run_refines_of_good (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅) (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode T choices) T)
    (hgood : WalkExecution.Good B (tape blue initial B bits encode T choices) T) :
    Core (reference blue initial B bits encode T choices).state T
      (fun v => ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk) ∧
    Aligned G (reference blue initial B bits encode T choices).state
      (reference blue initial B bits encode T choices).position
      ((LocalTokenRandom.run B bits T encode).eval G node choices) ∧
    (reference blue initial B bits encode T choices).state.overflow = false := by
  induction T with
  | zero => exact ⟨hinit,initial_aligned G initial node hstop,rfl⟩
  | succ T ih =>
      let past := (LocalTokenRandom.run B bits T encode).eval G node choices.1
      let ref := reference blue initial B bits encode T choices.1
      obtain ⟨hc,ha,hf⟩ := ih choices.1
        (physical_prefix G blue initial B bits T encode choices hphysical)
        (good_prefix blue initial B bits T encode choices hgood)
      have hb : ∀ v, (past v).blue = blue v := fun v =>
        (run_blue G B bits T encode node choices.1 v).trans (hblue v)
      have hpresent := reference_present blue initial B bits T encode choices.1
      have hphys := physical_last G blue initial B bits T encode choices hphysical
      have hfits : ∀ d, (WalkExecution.queues
          (fun _ => stepRequest blue ref.position (LocalTokenRandom.coins B bits encode choices.2))
          T ref.state d).length ≤ B := by
        intro d
        have hbnd := WalkExecution.queue_bound_of_good B
          (tape blue initial B bits encode (T+1) choices) (T+1) hgood T (by omega) ref.state d
        simpa only [WalkExecution.queues,tape_last blue initial B bits T encode choices] using hbnd
      exact ⟨body_core G B bits T encode blue ref.state ref.position past
          hc ha hpresent hf hb choices.2 hphys hfits,
        body_aligned G B bits T encode blue ref.state ref.position past hc ha hpresent hb choices.2,
        advance_no_overflow B T blue ref.state ref.position
          (LocalTokenRandom.coins B bits encode choices.2) hf hfits⟩

/-- The actual per-node reject bit: any queue overflow or too many distinct
IDs on one incident edge. -/
def localReject (B : ℕ) (view : View Id) (memory : LocalWalkProgram.Memory Id Token) : Bool :=
  memory.overflow || decide (∃ w ∈ view.neighbors, B < (memory.users w).card)

theorem localReject_eq_false (B : ℕ) (memory : LocalWalkProgram.Memory Id Token) (v : Id) :
    localReject B (view G v) memory = false ↔
      memory.overflow = false ∧ ∀ w, G.Adj v w → (memory.users w).card ≤ B := by
  simp only [localReject,Bool.or_eq_false_iff,decide_eq_false_iff_not,view,mem_filter,
    mem_univ,true_and,not_exists,not_and,not_lt]

def Accepted (B : ℕ) (node : Global G (LocalTokenRandom.Frame Id Token)) : Prop :=
  ∀ v, localReject B (view G v) (node v).walk = false

theorem crossers_nonadj (request : WalkExecution.Tape Token Id) (T : ℕ)
    (hphysical : Physical G request T) (v w : Id) (hadj : ¬G.Adj v w) :
    WalkExecution.crossers request T s(v,w) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨t,ht,⟨a,b⟩,hr,he⟩ := (WalkExecution.mem_crossers request T s(v,w) i).mp hi
  have hab := hphysical t ht i a b hr
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hadj hab
  · exact hadj hab.symm

/-- The local OR-check accepts exactly the ideal distinct-token congestion
event, on every physically supported execution, including executions on
which truncation actually occurs. -/
theorem acceptance (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅) (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode T choices) T) :
    Accepted G B ((LocalTokenRandom.run B bits T encode).eval G node choices) ↔
      WalkExecution.Good B (tape blue initial B bits encode T choices) T := by
  constructor
  · intro haccepted
    have hpass : ∀ v, ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk.overflow = false :=
      fun v => ((localReject_eq_false G B _ v).mp (haccepted v)).1
    obtain ⟨hcore,_,_⟩ := run_refines_of_pass G blue initial B bits T encode node
      hinit hstop hblue choices hphysical hpass
    intro e
    induction e using Sym2.inductionOn with
    | hf v w =>
      by_cases hadj : G.Adj v w
      · have hcount := ((localReject_eq_false G B _ v).mp (haccepted v)).2 w hadj
        rw [hcore.users v w,reference_unlimited,WalkExecution.unlimited_users] at hcount
        exact hcount
      · simp [crossers_nonadj G _ T hphysical v w hadj]
  · intro hgood
    obtain ⟨hcore,_,_⟩ := run_refines_of_good G blue initial B bits T encode node
      hinit hstop hblue choices hphysical hgood
    intro v
    apply (localReject_eq_false G B _ v).mpr
    refine ⟨hcore.overflow v,?_⟩
    intro w _
    rw [hcore.users v w,reference_unlimited,WalkExecution.unlimited_users]
    exact hgood s(v,w)

/-- Accepted real runs also equal the capped execution used by the path
extraction and immutable-pointer theorems. -/
theorem accepted_core (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅) (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode T choices) T)
    (haccepted : Accepted G B ((LocalTokenRandom.run B bits T encode).eval G node choices)) :
    Core (WalkExecution.capped B (tape blue initial B bits encode T choices) initial T) T
      (fun v => ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk) := by
  have hgood := (acceptance G blue initial B bits T encode node hinit hstop hblue choices hphysical).mp haccepted
  have hc := (run_refines_of_good G blue initial B bits T encode node hinit hstop hblue choices hphysical hgood).1
  rw [reference_unlimited] at hc
  rw [WalkExecution.capped_eq_unlimited_of_good B _ initial T hgood T le_rfl]
  exact hc

end
end Congest.LocalTokenRun
