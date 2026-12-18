import Congest.NodePhasePost
import Congest.NodePhaseSampleEndpoints

/-! Pointwise semantics of the complete concrete construction phase. -/

namespace Congest.NodePhaseSemantics

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset NodePhaseRoutes NodePhaseInstallation

noncomputable section
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining)
variable [graphDecidable : DecidableRel cfg.graph.Adj]
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

/-- The published remaining set and locally installed payload records are
those proved for one concrete sampled phase outcome. -/
def Matches (out : Global cfg.graph (NodePhase.State V cfg.r))
    (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) : Prop :=
  (∀ v, NodePhase.nextStatus (out v) =
    (⟨decide (v ∈ cfg.remainingVertices color trace),decide (v = cfg.source)⟩ : NodePhase.Status V)) ∧
  (∀ (k payloadBits : ℕ) (known : V → Fin k → Option (NodePayload.Value payloadBits)),
    NodePayloadDelivery.InstalledRecords cfg color trace hpositive k payloadBits
      (fun v => PhaseInstallation.payloadState (wireCode cfg) k payloadBits cfg.cap
        (view cfg.graph v) (NodePhase.installation (wireCode cfg) (out v)) (known v)))


/-- Number of still active non-source vertices in the actual local output. -/
def count (out : Global cfg.graph (NodePhase.State V cfg.r)) : ℕ :=
  (univ.filter (fun v => (NodePhase.nextStatus (out v)).member = true ∧ v ≠ cfg.source)).card

theorem count_eq (out : Global cfg.graph (NodePhase.State V cfg.r))
    (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (hmatch : Matches cfg out color trace hpositive) :
    count cfg out = Fintype.card Remaining - cfg.removed color trace := by
  have hs : univ.filter (fun v => (NodePhase.nextStatus (out v)).member = true ∧ v ≠ cfg.source) =
      (cfg.remainingVertices color trace).erase cfg.source := by
    ext v
    simp only [mem_filter,mem_univ,true_and,hmatch.1 v,decide_eq_true_eq,mem_erase]
    tauto
  unfold count
  rw [hs,card_erase_of_mem (cfg.source_mem_remainingVertices color trace),cfg.remainingVertices_card]
  omega

variable (color : Remaining → Bool) [LinearOrder (Delivery.Token cfg color)]
variable (bits tagBits : ℕ)
variable (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
variable (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
variable (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))

def tail : Program V (NodePhase.State V cfg.r) (NodePhase.State V cfg.r) :=
  (NodePhase.check cfg.cap treeOr).seq (NodePhasePost.program cfg bits tagBits encode tagEncode)

/-- Every positive creation/walk choice is followed by the actual check,
ACK and keep programs, yielding both parts of the phase specification. -/
theorem sampled_contract
    (hOr : ∀ (input : Global cfg.graph (NodePhase.CheckFrame V)) (coins : treeOr.Choices) v,
      (treeOr.eval cfg.graph input coins v).down = true ↔ ∃ u, (input u).down = true)
    (births : NodePhaseSample.Births cfg)
    (walkChoices : NodePhaseSample.WalkChoices cfg bits encode)
    (hbirths : 0 < (NodePhaseSample.birthLaw cfg color).weight births)
    (hwalk : 0 < (NodePhaseSample.walkLaw cfg color bits encode births).weight walkChoices)
    (choices : (tail cfg bits tagBits encode tagEncode treeOr).Choices) :
    Matches cfg ((tail cfg bits tagBits encode tagEncode treeOr).eval cfg.graph
      (NodePhaseSample.walked cfg color bits encode births walkChoices) choices)
      color (NodePhaseSample.trace cfg color bits encode births walkChoices)
        (NodePhaseSample.phase_positive cfg color bits encode births walkChoices hbirths hwalk) := by
  cases Subsingleton.elim (fun v w => Classical.propDecidable (cfg.graph.Adj v w)) graphDecidable
  letI : DecidableRel cfg.graph.Adj := fun v w => Classical.propDecidable (cfg.graph.Adj v w)
  let node := (NodePhase.check cfg.cap treeOr).eval cfg.graph
    (NodePhaseSample.walked cfg color bits encode births walkChoices) choices.1
  have hsample := NodePhaseSample.checked_ack_contract cfg color bits encode births walkChoices
    hbirths hwalk treeOr hOr choices.1
  have hcolors : ∀ v, (node v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v := by
    intro v
    simp only [node,NodePhase.check,eval_focus]
    rfl
  have haccepted := NodePhaseSample.actual_check_accepted cfg color bits encode births walkChoices
    hbirths hwalk treeOr hOr choices.1
  exact NodePhasePost.contract cfg color
    (NodePhaseSample.trace cfg color bits encode births walkChoices)
    (NodePhaseSample.phase_positive cfg color bits encode births walkChoices hbirths hwalk)
    bits tagBits encode tagEncode node
    hsample.1 hsample.2 hcolors haccepted choices.2

end
end Congest.NodePhaseSemantics
