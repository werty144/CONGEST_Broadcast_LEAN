import Congest.NodePhaseProbability
import Congest.PhaseKernel

/-! Concrete optimizer and local sampling laws for a construction phase. -/

namespace Congest.NodePhaseFlow

open NetworkProgram NetworkProgram.Program Sampling NetworkMatrix
open NodePhaseProbability

noncomputable section

universe u v
variable {Vertex : Type u} {Remaining : Type v}
variable [Fintype Vertex] [LinearOrder Vertex] [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : PhaseKernel.Config Vertex Remaining) (color : Remaining → Bool)

local instance graphDecidable : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance blueMembership : DecidablePred (fun v => v ∈ cfg.blue color) := fun _ => Classical.propDecidable _
local instance redMembership : DecidablePred (fun v => v ∈ cfg.red color) := fun _ => Classical.propDecidable _

def problem : ComputableProtocol.NetProblem cfg.graph (cfg.red color) (cfg.blue color) :=
  ComputableGraph.problem cfg.graph (cfg.red color) (cfg.blue color) cfg.r cfg.H
    cfg.vertices_ge_two cfg.r_pos cfg.r_le_vertices (cfg.disjoint color) cfg.neighbors

def indices (j : Variable cfg.graph (cfg.red color) (cfg.blue color)) :
    NodeFlow.Index (Fintype.card Vertex) :=
  NodeFlow.index (Fintype.card Vertex) (ComputableSteps.optimize (problem cfg color) cfg.H j)

def flow : Global cfg.graph (NodeFlow.State Vertex (Fintype.card Vertex)) :=
  NodeFlow.fullFlow cfg.graph (cfg.red color) (cfg.blue color) (problem cfg color) (indices cfg color)

def colors : Global cfg.graph (NodePhase.Colored Vertex) :=
  colorsFrom cfg.source cfg.embed color

def flowCode := NodePhase.flowProgram Vertex (Fintype.card Vertex) cfg.r cfg.H
  (by have h := cfg.vertices_ge_two; omega) cfg.r_pos cfg.r_le_vertices

theorem seed_initial :
    (fun v => NodePhase.seed Vertex (Fintype.card Vertex) cfg.r cfg.H
      (by have h := cfg.vertices_ge_two; omega) cfg.r_pos cfg.r_le_vertices
      (view cfg.graph v) (colors cfg color v)) =
      NodeOptimizerSetup.initial cfg.graph (cfg.red color) (cfg.blue color)
        (problem cfg color) cfg.r cfg.H cfg.r_pos cfg.r_le_vertices := rfl

/-- The actual phase's local flow code yields the exact certified optimizer
indices and the incoming values received across its physical graph edges. -/
theorem flow_eval (choices : (flowCode cfg).Choices) :
    (flowCode cfg).eval cfg.graph (colors cfg color) choices =
      fun v => (colors cfg color v, flow cfg color v) := by
  simp only [flowCode, NodePhase.flowProgram, eval_seq, eval_local, eval_frame]
  rw [seed_initial]
  have h := NodeFlow.program_eval cfg.graph (cfg.red color) (cfg.blue color) (problem cfg color)
    cfg.r cfg.H cfg.r_pos cfg.r_le_vertices rfl rfl rfl (cfg.disjoint color)
    (unframeChoices (NodePhase.Colored Vertex) (NodeFlow.program Vertex (Fintype.card Vertex) cfg.H) choices.2)
  funext v
  exact congrArg (fun x => (colors cfg color v, x)) (congrFun h v)

theorem flow_blue (v : Vertex) : (flow cfg color v).blue = decide (v ∈ cfg.blue color) := rfl

theorem policy (v : Row (cfg.blue color)) :
    (flow cfg color v.val).idLaw (view cfg.graph v.val) =
      ((cfg.exits color).step v).map (NodeFlow.physicalState (cfg.blue color)) :=
  NodeFlow.fullFlow_idLaw_optimizer cfg.graph (cfg.red color) (cfg.blue color) (problem cfg color)
    cfg.H cfg.H_pos v

theorem realVector :
    NodeFlow.realVector cfg.graph (cfg.red color) (cfg.blue color) (problem cfg color) (indices cfg color) =
      cfg.output color :=
  NodeFlow.realVector_optimizer cfg.graph (cfg.red color) (cfg.blue color) (problem cfg color)
    cfg.H cfg.H_pos

theorem injection (v : Row (cfg.blue color)) :
    (NodeFlow.value (Fintype.card Vertex) (flow cfg color v.val).injection : ℝ) =
      (cfg.flow color).injection v := by
  change (NodeFlow.value _ (NodeFlow.fullFlow _ _ _ (problem cfg color) (indices cfg color) v.val).injection : ℝ) = _
  rw [NodeFlow.fullFlow_injection]
  unfold NodeFlow.actualFlow FlowBridge.flow
  change FlowBridge.injectionValue cfg.graph (cfg.red color) (cfg.blue color)
    (NodeFlow.realVector cfg.graph (cfg.red color) (cfg.blue color) (problem cfg color) (indices cfg color)) v = _
  rw [realVector]
  rfl

theorem creation_probability (v : Row (cfg.blue color)) :
    ((flow cfg color v.val).creationProbability cfg.r : ℝ) =
      (cfg.flow color).injection v / cfg.r := by
  have hbound : NodeFlow.value (Fintype.card Vertex) (flow cfg color v.val).injection ≤ (cfg.r : ℚ) := by
    have hreal : (NodeFlow.value (Fintype.card Vertex) (flow cfg color v.val).injection : ℝ) ≤ (cfg.r : ℝ) := by
      rw [injection]
      exact cfg.injection_bound color v
    exact_mod_cast hreal
  rw [NodeFlow.LocalFlow.creationProbability_eq _ cfg.r cfg.r_pos hbound]
  push_cast
  rw [injection]

/-- The birth coin sampled at an actual red origin is precisely the initial
trial used by PhaseKernel, after dropping the active/blue labels. -/
theorem creation_initial (i : PhaseKernel.Config.RedOrigin color × Fin cfg.r) :
    (((flow cfg color (cfg.embed i.1.val)).creationLaw cfg.r).map
      (fun b => if b then some (cfg.embed i.1.val) else none)) =
      ((cfg.initial color i).map (NodeFlow.physicalState (cfg.blue color))) := by
  exact NodeFlow.creationLaw_initialToken (cfg.blue color) _ cfg.r (cfg.origin color i.1) _
    (div_nonneg ((cfg.flow color).injection_nonneg _) (by positivity))
    ((div_le_one (by exact_mod_cast cfg.r_pos)).mpr (cfg.injection_bound color _))
    (creation_probability cfg color (cfg.origin color i.1))

/-- Even for an arbitrary local flow frame, a positive neighbor-ID outcome
must name one of the incident ports used to define its local law. -/
theorem local_policy_support {n : ℕ} (node : View Vertex) (frame : NodeFlow.State Vertex n node)
    (w : Vertex) (h : 0 < (frame.idLaw node).weight (some w)) : w ∈ node.neighbors := by
  by_contra hn
  have hz : (frame.idLaw node).weight (some w) = 0 := by
    rw [NodeFlow.LocalFlow.idLaw, ← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
    unfold Distribution.expect
    apply Finset.sum_eq_zero
    intro p _
    cases p with
    | none => simp
    | some p =>
      have hp : p.val ≠ w := fun he => hn (he ▸ p.property)
      simp [hp]
  linarith

theorem policy_support (v w : Vertex) (h : 0 < ((flow cfg color v).idLaw (view cfg.graph v)).weight (some w)) :
    cfg.graph.Adj v w :=
  port_adj cfg.graph v ⟨w, local_policy_support (view cfg.graph v) (flow cfg color v) w h⟩

theorem kernel (t : ℕ) (state : Flow.Exits.State (Row (cfg.blue color)) (FlowBridge.Blue (cfg.blue color))) :
    ((cfg.exits color).kernel t state).map (NodeFlow.physicalState (cfg.blue color)) =
      LocalTokenRandom.kernel (fun v => decide (v ∈ cfg.blue color))
        (fun v => (flow cfg color v).idLaw (view cfg.graph v)) t
        (NodeFlow.physicalState (cfg.blue color) state) := by
  cases state with
  | inl v =>
    simp only [Flow.Exits.kernel, NodeFlow.physicalState, LocalTokenRandom.kernel, v.property,
      decide_false, Bool.false_eq_true, if_false]
    exact (policy cfg color v).symm
  | inr b =>
    apply LocalRandomness.distribution_eq_of_expect
    intro f
    cases b with
    | none => simp [Flow.Exits.kernel, NodeFlow.physicalState, LocalTokenRandom.kernel,
        Distribution.expect_map, Distribution.expect_pure]
    | some b => simp [Flow.Exits.kernel, NodeFlow.physicalState, LocalTokenRandom.kernel,
        Distribution.expect_map, Distribution.expect_pure, b.property]

end
end Congest.NodePhaseFlow
