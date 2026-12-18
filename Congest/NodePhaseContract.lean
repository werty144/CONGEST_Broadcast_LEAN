import Congest.NodePhaseSemantics
import Congest.NodePhaseLaw

/-! The full distributed phase refines its explicit mathematical kernel. -/

namespace Congest.NodePhaseContract

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset NodePhaseRoutes NodePhaseInstallation NodePhaseLaw

noncomputable section
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining)
variable [graphDecidable : DecidableRel cfg.graph.Adj]
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

/-- Source-inclusive membership, in the caller's network interpreter. -/
def initial : Global cfg.graph (NodePhase.Input V) :=
  fun v => NodePhaseProbability.statusFrom cfg.source cfg.embed v

variable (bits tagBits : ℕ)
variable (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
variable (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
variable (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))


/-- The sample memory as a plain product of node memories. -/
def sampledNode (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    V → NodePhase.Memory V cfg.r := fun v =>
  NodePhaseSample.walked cfg (color cfg bits tagBits encode tagEncode treeOr choice) bits encode
    (births cfg bits tagBits encode tagEncode treeOr choice)
    (walkChoices cfg bits tagBits encode tagEncode treeOr choice) v

/-- The phase's actual prefix computes the canonical colored optimizer state,
creates tokens and executes precisely the recorded finite walk choices. -/
theorem eval_eq_tail (choice : Choices cfg bits tagBits encode tagEncode treeOr) :
    (code cfg bits tagBits encode tagEncode treeOr).eval cfg.graph (initial cfg) choice =
      (NodePhaseSemantics.tail cfg bits tagBits encode tagEncode treeOr).eval cfg.graph
        (sampledNode cfg bits tagBits encode tagEncode treeOr choice)
        ⟨checkChoices cfg bits tagBits encode tagEncode treeOr choice,
          ackChoices cfg bits tagBits encode tagEncode treeOr choice,
          keepChoices cfg bits tagBits encode tagEncode treeOr choice⟩ := by
  cases Subsingleton.elim (fun v w => Classical.propDecidable (cfg.graph.Adj v w)) graphDecidable
  letI : DecidableRel cfg.graph.Adj := fun v w => Classical.propDecidable (cfg.graph.Adj v w)
  change (NodePhaseSemantics.tail cfg bits tagBits encode tagEncode treeOr).eval cfg.graph
    (afterSampling cfg bits tagBits encode tagEncode treeOr choice)
    ⟨checkChoices cfg bits tagBits encode tagEncode treeOr choice,
      ackChoices cfg bits tagBits encode tagEncode treeOr choice,
      keepChoices cfg bits tagBits encode tagEncode treeOr choice⟩ = _
  rw [prefix_eval]
  rfl

/-- A positive local prefix yields the complete phase specification; the
following check, ACK, and keep choices are arbitrary. -/
theorem of_prefix_positive
    (hOr : ∀ (initial : Global cfg.graph (NodePhase.CheckFrame V)) (coins : treeOr.Choices) v,
      (treeOr.eval cfg.graph initial coins v).down = true ↔ ∃ u, (initial u).down = true)
    (choice : Choices cfg bits tagBits encode tagEncode treeOr)
    (hbirths : 0 < (NodePhaseSample.birthLaw cfg
      (color cfg bits tagBits encode tagEncode treeOr choice)).weight
      (births cfg bits tagBits encode tagEncode treeOr choice))
    (hwalk : 0 < (NodePhaseSample.walkLaw cfg
      (color cfg bits tagBits encode tagEncode treeOr choice) bits encode
      (births cfg bits tagBits encode tagEncode treeOr choice)).weight
      (walkChoices cfg bits tagBits encode tagEncode treeOr choice)) :
    ∃ hp : 0 < cfg.law.weight (outcome cfg bits tagBits encode tagEncode treeOr choice),
      NodePhaseSemantics.Matches cfg
        ((code cfg bits tagBits encode tagEncode treeOr).eval cfg.graph (initial cfg) choice)
        (color cfg bits tagBits encode tagEncode treeOr choice)
        (trace cfg bits tagBits encode tagEncode treeOr choice) hp := by
  letI : LinearOrder (Delivery.Token cfg (color cfg bits tagBits encode tagEncode treeOr choice)) :=
    tokenOrder cfg _
  let hp := NodePhaseSample.phase_positive cfg
    (color cfg bits tagBits encode tagEncode treeOr choice) bits encode
    (births cfg bits tagBits encode tagEncode treeOr choice)
    (walkChoices cfg bits tagBits encode tagEncode treeOr choice) hbirths hwalk
  refine ⟨hp,?_⟩
  rw [eval_eq_tail]
  exact NodePhaseSemantics.sampled_contract cfg
    (color cfg bits tagBits encode tagEncode treeOr choice) bits tagBits encode tagEncode treeOr hOr
    (births cfg bits tagBits encode tagEncode treeOr choice)
    (walkChoices cfg bits tagBits encode tagEncode treeOr choice) hbirths hwalk _


/-- The actual complete phase, on every positive execution, has a positive
canonical outcome with the precise next-status and installed-record meaning. -/
theorem contract
    (hOr : ∀ (initial : Global cfg.graph (NodePhase.CheckFrame V)) (coins : treeOr.Choices) v,
      (treeOr.eval cfg.graph initial coins v).down = true ↔ ∃ u, (initial u).down = true)
    (choice : Choices cfg bits tagBits encode tagEncode treeOr)
    (hpositive : 0 < ((code cfg bits tagBits encode tagEncode treeOr).law cfg.graph (initial cfg)).weight choice) :
    ∃ hp : 0 < cfg.law.weight (outcome cfg bits tagBits encode tagEncode treeOr choice),
      NodePhaseSemantics.Matches cfg
        ((code cfg bits tagBits encode tagEncode treeOr).eval cfg.graph (initial cfg) choice)
        (color cfg bits tagBits encode tagEncode treeOr choice)
        (trace cfg bits tagBits encode tagEncode treeOr choice) hp := by
  cases Subsingleton.elim (fun v w => Classical.propDecidable (cfg.graph.Adj v w)) graphDecidable
  letI : DecidableRel cfg.graph.Adj := fun v w => Classical.propDecidable (cfg.graph.Adj v w)
  have hpre := prefix_positive cfg bits tagBits encode tagEncode treeOr choice hpositive
  exact of_prefix_positive cfg bits tagBits encode tagEncode treeOr hOr choice hpre.1 hpre.2

/-- Concrete one-bit flooding discharges the phase's global acceptance
check, so this theorem has no check-implementation premise. -/
theorem concrete_contract (R : ℕ) (hG : cfg.graph.Connected)
    (hR : ∀ v, cfg.graph.dist cfg.source v ≤ R)
    (choice : Choices cfg bits tagBits encode tagEncode (BooleanFlood.program V R))
    (hpositive : 0 < ((code cfg bits tagBits encode tagEncode (BooleanFlood.program V R)).law
      cfg.graph (initial cfg)).weight choice) :
    ∃ hp : 0 < cfg.law.weight (outcome cfg bits tagBits encode tagEncode (BooleanFlood.program V R) choice),
      NodePhaseSemantics.Matches cfg
        ((code cfg bits tagBits encode tagEncode (BooleanFlood.program V R)).eval cfg.graph (initial cfg) choice)
        (color cfg bits tagBits encode tagEncode (BooleanFlood.program V R) choice)
        (trace cfg bits tagBits encode tagEncode (BooleanFlood.program V R) choice) hp :=
  contract cfg bits tagBits encode tagEncode (BooleanFlood.program V R)
    (BooleanFlood.correct cfg.graph hG cfg.source R hR) choice hpositive


/-- Existential form for composing arbitrary successive remaining sets. -/
theorem exists_contract (R : ℕ) (hG : cfg.graph.Connected)
    (hR : ∀ v, cfg.graph.dist cfg.source v ≤ R)
    (choice : Choices cfg bits tagBits encode tagEncode (BooleanFlood.program V R))
    (hpositive : 0 < ((code cfg bits tagBits encode tagEncode (BooleanFlood.program V R)).law
      cfg.graph (initial cfg)).weight choice) :
    ∃ (c : Remaining → Bool) (tr : cfg.Trace c) (hp : 0 < cfg.law.weight ⟨c,tr⟩),
      NodePhaseSemantics.Matches cfg
        ((code cfg bits tagBits encode tagEncode (BooleanFlood.program V R)).eval cfg.graph (initial cfg) choice)
        c tr hp := by
  obtain ⟨hp,hm⟩ := concrete_contract cfg bits tagBits encode tagEncode R hG hR choice hpositive
  exact ⟨_,_,hp,hm⟩

end
end Congest.NodePhaseContract
