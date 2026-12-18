import Congest.LocalTokenSupport
import Congest.NodeCreation
import Congest.TraceExecution

/-!
# Exact transport between labelled token states and physical node states

The disjoint active/blue partition makes `physicalState` a bijection. The
local rational policies already equal the corresponding labelled step laws.
This file transports that equality to complete trajectories and identifies
the actual request tape, so success and edge-congestion events are unchanged.
-/

namespace Congest.StateTransport

open Sampling Sampling.Flow.Exits LocalRandomness NetworkMatrix
noncomputable section
universe u

namespace Distribution

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem map_pure (a : A) (f : A → B) :
    (Sampling.Distribution.pure a).map f = Sampling.Distribution.pure (f a) := by
  apply distribution_eq_of_expect
  intro g
  simp only [Sampling.Distribution.expect_map,Sampling.Distribution.expect_pure]

theorem map_id (μ : Sampling.Distribution A) : μ.map id = μ := by
  apply distribution_eq_of_expect
  intro f
  simp only [Sampling.Distribution.expect_map,Function.comp_def,id_eq]

theorem map_injective_weight (μ : Sampling.Distribution A) (f : A → B)
    (hf : Function.Injective f) (a : A) : (μ.map f).weight (f a) = μ.weight a := by
  rw [← (μ.map f).expect_indicator_eq_weight,Sampling.Distribution.expect_map]
  simp only [hf.eq_iff,Sampling.Distribution.expect_indicator_eq_weight]

theorem map_snoc {S T : Type*} (f : S → T) (n : ℕ) (past : Fin (n+1) → S) (last : S) :
    (fun t : Fin (n+1+1) => f (Fin.snoc (α := fun _ => S) past last t)) =
      Fin.snoc (α := fun _ => T) (fun t => f (past t)) (f last) := by
  funext t
  refine Fin.lastCases ?_ (fun j => ?_) t <;> simp

/-- Kernel conjugacy transports the entire finite Markov history, with no
independence or injectivity requirement on the state map. -/
theorem trajectories_map_expect (μ : Sampling.Distribution A)
    (K : ℕ → A → Sampling.Distribution A) (L : ℕ → B → Sampling.Distribution B)
    (f : A → B) (hK : ∀ t a, (K t a).map f = L t (f a))
    (T : ℕ) (g : (Fin (T+1) → B) → ℝ) :
    (μ.trajectories K T).expect (fun trace => g (fun t => f (trace t))) =
      ((μ.map f).trajectories L T).expect g := by
  induction T with
  | zero =>
      simp only [Sampling.Distribution.trajectories,Sampling.Distribution.expect_map]
  | succ T ih =>
      simp only [Sampling.Distribution.trajectories,Sampling.Distribution.expect_bind,
        Sampling.Distribution.expect_map,map_snoc]
      have inner (past : Fin (T+1) → A) :
          (K T (past (Fin.last T))).expect
            (fun next => g (Fin.snoc (fun t => f (past t)) (f next))) =
          (L T (f (past (Fin.last T)))).expect
            (fun next => g (Fin.snoc (fun t => f (past t)) next)) := by
        rw [← hK T (past (Fin.last T)),Sampling.Distribution.expect_map]
      simp_rw [inner]
      exact ih (fun past => (L T (past (Fin.last T))).expect (fun next => g (Fin.snoc past next)))

theorem trajectories_map (μ : Sampling.Distribution A)
    (K : ℕ → A → Sampling.Distribution A) (L : ℕ → B → Sampling.Distribution B)
    (f : A → B) (hK : ∀ t a, (K t a).map f = L t (f a)) (T : ℕ) :
    (μ.trajectories K T).map (fun trace t => f (trace t)) = (μ.map f).trajectories L T := by
  apply distribution_eq_of_expect
  intro g
  rw [Sampling.Distribution.expect_map]
  exact trajectories_map_expect μ K L f hK T g

end Distribution

variable {V : Type u} [Fintype V] [DecidableEq V] (blue : Set V)
variable [DecidablePred (fun v => v ∈ blue)]

abbrev TokenState := Flow.Exits.State (Row blue) (FlowBridge.Blue blue)

def labelState : Option V → TokenState blue
  | none => .inr none
  | some v => if hv : v ∈ blue then .inr (some ⟨v,hv⟩) else .inl ⟨v,hv⟩

@[simp] theorem label_physical (s : TokenState blue) :
    labelState blue (NodeFlow.physicalState blue s) = s := by
  cases s with
  | inl v => simp [labelState,NodeFlow.physicalState,v.property]
  | inr b => cases b with
    | none => rfl
    | some b => simp [labelState,NodeFlow.physicalState,b.property]

@[simp] theorem physical_label (s : Option V) :
    NodeFlow.physicalState blue (labelState blue s) = s := by
  cases s with
  | none => rfl
  | some v => by_cases hv : v ∈ blue <;> simp [labelState,NodeFlow.physicalState,hv]

def physicalEquiv : TokenState blue ≃ Option V where
  toFun := NodeFlow.physicalState blue
  invFun := labelState blue
  left_inv := label_physical blue
  right_inv := physical_label blue

theorem physical_eq_trace (s : TokenState blue) :
    NodeFlow.physicalState blue s = TraceExecution.physicalState Subtype.val Subtype.val s := by
  cases s with
  | inl v => rfl
  | inr b => cases b <;> rfl

def blueBool (v : V) : Bool := decide (v ∈ blue)

variable {I : Type u} [Fintype I] [DecidableEq I]

def physicalHistory (T : ℕ) (trace : I → Fin (T+1) → TokenState blue) :
    Fin (T+1) → I → Option V := fun t i => NodeFlow.physicalState blue (trace i t)

def labelHistory (T : ℕ) (history : Fin (T+1) → I → Option V) :
    I → Fin (T+1) → TokenState blue := fun i t => labelState blue (history t i)

@[simp] theorem label_physical_history (T : ℕ) (trace : I → Fin (T+1) → TokenState blue) :
    labelHistory blue T (physicalHistory blue T trace) = trace := by
  funext i t
  exact label_physical blue (trace i t)

@[simp] theorem physical_label_history (T : ℕ) (history : Fin (T+1) → I → Option V) :
    physicalHistory blue T (labelHistory blue T history) = history := by
  funext t i
  exact physical_label blue (history t i)

section Kernels

variable {F : Flow (Row blue)} (L : F.Exits (FlowBridge.Blue blue))
variable (policy : V → Sampling.Distribution (Option V))
variable (hpolicy : ∀ v : Row blue, policy v.val = (L.step v).map (NodeFlow.physicalState blue))
include hpolicy

theorem kernel_transport (t : ℕ) (s : TokenState blue) :
    (L.kernel t s).map (NodeFlow.physicalState blue) =
      LocalTokenRandom.kernel (blueBool blue) policy t (NodeFlow.physicalState blue s) := by
  cases s with
  | inl v =>
      simpa only [Flow.Exits.kernel,NodeFlow.physicalState,LocalTokenRandom.kernel,blueBool,
        v.property,decide_false,Bool.false_eq_true,if_false] using (hpolicy v).symm
  | inr b =>
      cases b with
      | none => exact Distribution.map_pure (.inr none) (NodeFlow.physicalState blue)
      | some b =>
          simpa only [Flow.Exits.kernel,NodeFlow.physicalState,LocalTokenRandom.kernel,blueBool,
            b.property,decide_true,if_true] using
            Distribution.map_pure (Sum.inr (some b)) (NodeFlow.physicalState blue)

theorem trajectories_transport (μ : Sampling.Distribution (TokenState blue)) (T : ℕ) :
    (L.traces μ T).map (fun trace t => NodeFlow.physicalState blue (trace t)) =
      (μ.map (NodeFlow.physicalState blue)).trajectories
        (LocalTokenRandom.kernel (blueBool blue) policy) T :=
  Distribution.trajectories_map μ L.kernel (LocalTokenRandom.kernel (blueBool blue) policy)
    (NodeFlow.physicalState blue) (kernel_transport blue L policy hpolicy) T

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem joint_kernel_transport (t : ℕ) (s : I → TokenState blue) :
    (IndependentTrajectories.jointKernel (fun (_ : I) => L.kernel) t s).map
      (fun state i => NodeFlow.physicalState blue (state i)) =
      IndependentTrajectories.jointKernel
        (fun (_ : I) => LocalTokenRandom.kernel (blueBool blue) policy) t
        (fun i => NodeFlow.physicalState blue (s i)) := by
  rw [IndependentTrajectories.jointKernel,independent_map]
  congr 1
  funext i
  exact kernel_transport blue L policy hpolicy t (s i)

/-- The complete independent labelled-token law is exactly the physical
joint-history law used by the real local sampler, after transposition. -/
theorem independent_trajectories_transport (μ : I → Sampling.Distribution (TokenState blue)) (T : ℕ) :
    (Sampling.Distribution.independent (fun i => L.traces (μ i) T)).map
      (fun trace t i => NodeFlow.physicalState blue (trace i t)) =
      (Sampling.Distribution.independent (fun i => (μ i).map (NodeFlow.physicalState blue))).trajectories
        (IndependentTrajectories.jointKernel
          (fun (_ : I) => LocalTokenRandom.kernel (blueBool blue) policy)) T := by
  have hm : (fun trace : I → Fin (T+1) → TokenState blue =>
      fun t i => NodeFlow.physicalState blue (trace i t)) =
      fun trace => (fun history t i => NodeFlow.physicalState blue (history t i))
        (IndependentTrajectories.transpose T trace) := rfl
  rw [hm]
  rw [← LocalRandomness.map_map (Sampling.Distribution.independent (fun i => L.traces (μ i) T))
    (IndependentTrajectories.transpose T)
    (fun history t i => NodeFlow.physicalState blue (history t i))]
  simp only [Flow.Exits.traces]
  rw [IndependentTrajectories.trajectory_law]
  rw [Distribution.trajectories_map _ _ _ _ (joint_kernel_transport blue L policy hpolicy)]
  rw [independent_map]

/-- Recovering the labels in a physical joint history gives exactly the
independent labelled-token trajectories used by the phase analysis. -/
theorem labelled_history_law (μ : I → Sampling.Distribution (TokenState blue)) (T : ℕ) :
    ((Sampling.Distribution.independent (fun i => (μ i).map (NodeFlow.physicalState blue))).trajectories
      (IndependentTrajectories.jointKernel
        (fun (_ : I) => LocalTokenRandom.kernel (blueBool blue) policy)) T).map (labelHistory blue T) =
      Sampling.Distribution.independent (fun i => L.traces (μ i) T) := by
  rw [← independent_trajectories_transport blue L policy hpolicy μ T,LocalRandomness.map_map]
  have hid : (fun trace : I → Fin (T+1) → TokenState blue =>
      labelHistory blue T (fun t i => NodeFlow.physicalState blue (trace i t))) = id := by
    funext trace
    exact label_physical_history blue T trace
  rw [hid,Distribution.map_id]

theorem labelled_history_positive (μ : I → Sampling.Distribution (TokenState blue)) (T : ℕ)
    (history : Fin (T+1) → I → Option V)
    (hhistory : 0 < ((Sampling.Distribution.independent
      (fun i => (μ i).map (NodeFlow.physicalState blue))).trajectories
      (IndependentTrajectories.jointKernel
        (fun (_ : I) => LocalTokenRandom.kernel (blueBool blue) policy)) T).weight history) :
    0 < (Sampling.Distribution.independent (fun i => L.traces (μ i) T)).weight
      (labelHistory blue T history) := by
  rw [← labelled_history_law blue L policy hpolicy μ T]
  exact LocalTokenSupport.Distribution.positive_map_atom _ _ history hhistory

end Kernels

theorem movement_eq (before after : I → TokenState blue) :
    LocalTokenSupport.movement (blueBool blue)
      (fun i => NodeFlow.physicalState blue (before i))
      (fun i => NodeFlow.physicalState blue (after i)) =
      fun i => TraceExecution.move Subtype.val Subtype.val (before i) (after i) := by
  funext i
  cases hb : before i with
  | inl a =>
      cases ha : after i with
      | inl b => simp [LocalTokenSupport.movement,blueBool,NodeFlow.physicalState,
          TraceExecution.move,hb,ha,a.property]
      | inr b => cases b with
        | none => simp [LocalTokenSupport.movement,blueBool,NodeFlow.physicalState,
            TraceExecution.move,hb,ha,a.property]
        | some b => simp [LocalTokenSupport.movement,blueBool,NodeFlow.physicalState,
            TraceExecution.move,hb,ha,a.property]
  | inr b => cases b with
    | none => simp [LocalTokenSupport.movement,NodeFlow.physicalState,TraceExecution.move,hb]
    | some b => simp [LocalTokenSupport.movement,blueBool,NodeFlow.physicalState,
        TraceExecution.move,hb,b.property]

theorem historyTape_eq (T : ℕ) (trace : I → Fin (T+1) → TokenState blue) :
    LocalTokenSupport.historyTape (blueBool blue) T
      (fun t i => NodeFlow.physicalState blue (trace i t)) =
      TraceExecution.tape Subtype.val Subtype.val (T := T) trace := by
  funext t i
  by_cases ht : t < T
  · simp only [LocalTokenSupport.historyTape,TraceExecution.tape,if_pos ht]
    exact congrFun (movement_eq blue (fun i => TracePaths.stateAt (trace i) t)
      (fun i => TracePaths.stateAt (trace i) (t+1))) i
  · simp [LocalTokenSupport.historyTape,TraceExecution.tape,ht]

/-- Applying labels to an actual ghost history gives exactly its actual
movement request tape. This includes death and absorption at blue nodes. -/
theorem labelHistory_tape (T : ℕ) (history : Fin (T+1) → I → Option V) :
    TraceExecution.tape Subtype.val Subtype.val (labelHistory blue T history) =
      LocalTokenSupport.historyTape (blueBool blue) T history := by
  rw [← historyTape_eq blue T (labelHistory blue T history)]
  change LocalTokenSupport.historyTape (blueBool blue) T
    (physicalHistory blue T (labelHistory blue T history)) = _
  rw [physical_label_history]

theorem labelHistory_start (T : ℕ) (history : Fin (T+1) → I → Option V) :
    TraceExecution.start Subtype.val Subtype.val (labelHistory blue T history) = history 0 := by
  funext i
  change TraceExecution.physicalState Subtype.val Subtype.val
    (TracePaths.stateAt (labelHistory blue T history i) 0) = history 0 i
  rw [← physical_eq_trace]
  simp only [TracePaths.stateAt,Nat.zero_min,labelHistory]
  exact physical_label blue (history 0 i)

end
end Congest.StateTransport
