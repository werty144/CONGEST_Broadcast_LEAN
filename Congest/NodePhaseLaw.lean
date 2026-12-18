import Congest.NodePhaseSampleEndpoints
import Congest.ProgramChoiceLaws

/-! Exact outcome law of the complete actual local construction phase. -/

set_option maxHeartbeats 1000000

namespace Congest.NodePhaseLaw

open NetworkProgram NetworkProgram.Program Sampling PhaseKernel
noncomputable section
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining)
local instance graphAdj : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

/-- Analysis uses the actual lexicographic wire-ID order. No global token
enumeration or graph-dependent ordering is chosen. -/
def tokenOrder (color : Remaining → Bool) : LinearOrder (Delivery.Token cfg color) :=
  LinearOrder.lift' (fun i : Delivery.Token cfg color => NodePhase.token (cfg.embed i.1.val) i.2) (by
    intro i j h
    have hp := congrArg ofLex h
    apply Prod.ext
    · exact Subtype.ext (cfg.embed_injective (congrArg Prod.fst hp))
    · exact congrArg (fun p : V × Fin cfg.r => p.2) hp)

variable (bits tagBits : ℕ) (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
variable (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
variable (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))

def code : Program V (NodePhase.Input V) (NodePhase.State V cfg.r) :=
  NodePhase.program (Fintype.card V) cfg.r cfg.H cfg.cap bits tagBits
    (by have h := cfg.vertices_ge_two; omega) cfg.r_pos cfg.r_le_vertices encode tagEncode treeOr

def input : Global cfg.graph (NodePhase.Input V) :=
  NodePhaseProbability.statusFrom cfg.source cfg.embed

abbrev Choices := (code cfg bits tagBits encode tagEncode treeOr).Choices

def color (choice : Choices cfg bits tagBits encode tagEncode treeOr) : Remaining → Bool :=
  fun o => (choice.1 (cfg.embed o)).down

def births (choice : Choices cfg bits tagBits encode tagEncode treeOr) : NodePhaseSample.Births cfg :=
  choice.2.2.1

def flowChoices (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhaseFlow.flowCode cfg).Choices := choice.2.1

def samplingChoices (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode).Choices := choice.2.2.2.1

def walkChoices (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    NodePhaseSample.WalkChoices cfg bits encode :=
  unframeChoices (NodePhase.State V cfg.r) (LocalTokenRandom.run cfg.cap bits (8*cfg.H) encode)
    (samplingChoices cfg bits tagBits encode tagEncode treeOr choice).2.1

def checkChoices (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhase.check (r := cfg.r) cfg.cap treeOr).Choices := choice.2.2.2.2.1

def ackChoices (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhase.acknowledgements cfg.r cfg.cap bits (8*cfg.H) encode).Choices := choice.2.2.2.2.2.1

def keepChoices (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).Choices := choice.2.2.2.2.2.2

def trace (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    cfg.Trace (color cfg bits tagBits encode tagEncode treeOr choice) :=
  NodePhaseSample.trace cfg (color cfg bits tagBits encode tagEncode treeOr choice) bits encode
    (births cfg bits tagBits encode tagEncode treeOr choice)
    (walkChoices cfg bits tagBits encode tagEncode treeOr choice)

def outcome (choice : Choices cfg bits tagBits encode tagEncode treeOr) : Σ c, cfg.Trace c :=
  ⟨color cfg bits tagBits encode tagEncode treeOr choice,trace cfg bits tagBits encode tagEncode treeOr choice⟩

/-- The real state after the sampling stage, before checking. -/
def afterSampling (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    Global cfg.graph (NodePhase.State V cfg.r) :=
  (NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode).eval cfg.graph
    ((NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).eval cfg.graph
      ((NodePhaseFlow.flowCode cfg).eval cfg.graph
        ((NodePhase.colorProgram V).eval cfg.graph (input cfg) choice.1)
        (flowChoices cfg bits tagBits encode tagEncode treeOr choice))
      (births cfg bits tagBits encode tagEncode treeOr choice))
    (samplingChoices cfg bits tagBits encode tagEncode treeOr choice)

theorem color_eval (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhase.colorProgram V).eval cfg.graph (input cfg) choice.1 =
      NodePhaseFlow.colors cfg (color cfg bits tagBits encode tagEncode treeOr choice) :=
  NodePhaseProbability.color_eval cfg.graph cfg.source cfg.embed cfg.source_outside choice.1

theorem flow_eval (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhaseFlow.flowCode cfg).eval cfg.graph
      ((NodePhase.colorProgram V).eval cfg.graph (input cfg) choice.1)
      (flowChoices cfg bits tagBits encode tagEncode treeOr choice) =
      NodePhaseSample.input cfg (color cfg bits tagBits encode tagEncode treeOr choice) := by
  rw [color_eval]
  exact NodePhaseFlow.flow_eval cfg _ _

theorem creation_eval (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).eval cfg.graph
      ((NodePhaseFlow.flowCode cfg).eval cfg.graph
        ((NodePhase.colorProgram V).eval cfg.graph (input cfg) choice.1)
        (flowChoices cfg bits tagBits encode tagEncode treeOr choice))
      (births cfg bits tagBits encode tagEncode treeOr choice) =
      NodePhaseSample.created cfg (color cfg bits tagBits encode tagEncode treeOr choice)
        (births cfg bits tagBits encode tagEncode treeOr choice) := by
  rw [flow_eval]
  rfl

/-- Canonical prefix evaluation; all graph-free flow, birth and sampling
instructions have actually executed in the left-hand side. -/
theorem prefix_eval (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    afterSampling cfg bits tagBits encode tagEncode treeOr choice =
      NodePhaseSample.walked cfg (color cfg bits tagBits encode tagEncode treeOr choice) bits encode
        (births cfg bits tagBits encode tagEncode treeOr choice)
        (walkChoices cfg bits tagBits encode tagEncode treeOr choice) := by
  rw [afterSampling,creation_eval]
  simp only [NodePhase.sampling,eval_focus]
  rfl

/-- Positive probability for the full real execution gives positive
probability for both parts of its canonical creation/sampling prefix. -/
theorem prefix_positive (choice : Choices cfg bits tagBits encode tagEncode treeOr)
    (hp : 0 < ((code cfg bits tagBits encode tagEncode treeOr).law cfg.graph (input cfg)).weight choice) :
    0 < (NodePhaseSample.birthLaw cfg (color cfg bits tagBits encode tagEncode treeOr choice)).weight
        (births cfg bits tagBits encode tagEncode treeOr choice) ∧
    0 < (NodePhaseSample.walkLaw cfg (color cfg bits tagBits encode tagEncode treeOr choice) bits encode
      (births cfg bits tagBits encode tagEncode treeOr choice)).weight
        (walkChoices cfg bits tagBits encode tagEncode treeOr choice) := by
  have h₁ := positive_seq cfg.graph _ _ (input cfg) choice hp
  have h₂ := positive_seq cfg.graph _ _ _ choice.2 h₁.2
  have h₃ := positive_seq cfg.graph _ _ _ choice.2.2 h₂.2
  have h₄ := positive_seq cfg.graph _ _ _ choice.2.2.2 h₃.2
  have hb := h₃.1
  have hw := h₄.1
  change 0 < ((NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).law cfg.graph
    ((NodePhaseFlow.flowCode cfg).eval cfg.graph
      ((NodePhase.colorProgram V).eval cfg.graph (input cfg) choice.1)
      (flowChoices cfg bits tagBits encode tagEncode treeOr choice))).weight
    (births cfg bits tagBits encode tagEncode treeOr choice) at hb
  rw [flow_eval] at hb
  change 0 < ((NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode).law cfg.graph
    ((NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).eval cfg.graph
      ((NodePhaseFlow.flowCode cfg).eval cfg.graph
        ((NodePhase.colorProgram V).eval cfg.graph (input cfg) choice.1)
        (flowChoices cfg bits tagBits encode tagEncode treeOr choice))
      (births cfg bits tagBits encode tagEncode treeOr choice))).weight
    (samplingChoices cfg bits tagBits encode tagEncode treeOr choice) at hw
  rw [creation_eval] at hw
  refine ⟨hb,?_⟩
  simpa only [NodePhase.sampling,focus_weight] using hw

end
end Congest.NodePhaseLaw
