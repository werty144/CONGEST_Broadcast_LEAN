import Congest.NodePhaseLawExact
import Congest.NodePhaseContract

/-! Expected remaining membership for the actual graph-free phase program. -/

namespace Congest.NodePhaseExpectation

open NetworkProgram NetworkProgram.Program Sampling PhaseKernel NodePhaseLaw
noncomputable section
set_option maxHeartbeats 500000
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) [graphDecidable : DecidableRel cfg.graph.Adj]
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _
variable (bits tagBits : ℕ) (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
variable (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
variable (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))

/-- The count of actual membership bits after the complete distributed phase
has the exact expectation of the analyzed finite remaining-set kernel. -/
theorem expected_count
    (hOr : ∀ (initial : Global cfg.graph (NodePhase.CheckFrame V)) (coins : treeOr.Choices) v,
      (treeOr.eval cfg.graph initial coins v).down = true ↔ ∃ u, (initial u).down = true) :
    (code cfg bits tagBits encode tagEncode treeOr).expect cfg.graph
      (NodePhaseContract.initial cfg) (fun out => (NodePhaseSemantics.count cfg out : ℝ)) =
      cfg.law.expect (fun w => ((Fintype.card Remaining - cfg.removed w.1 w.2 : ℕ) : ℝ)) := by
  cases Subsingleton.elim (fun v w => Classical.propDecidable (cfg.graph.Adj v w)) graphDecidable
  letI : DecidableRel cfg.graph.Adj := fun v w => Classical.propDecidable (cfg.graph.Adj v w)
  unfold Program.expect
  calc
    _ = ((code cfg bits tagBits encode tagEncode treeOr).law cfg.graph (input cfg)).expect
        (fun choice => ((Fintype.card Remaining - cfg.removed
          (color cfg bits tagBits encode tagEncode treeOr choice)
          (trace cfg bits tagBits encode tagEncode treeOr choice) : ℕ) : ℝ)) := by
      apply expect_congr_positive
      intro choice hp
      obtain ⟨hout,hmatch⟩ := NodePhaseContract.contract cfg bits tagBits encode tagEncode treeOr hOr choice hp
      exact congrArg (fun n : ℕ => (n : ℝ)) (NodePhaseSemantics.count_eq cfg _ _ _ hout hmatch)
    _ = _ := outcome_expect cfg bits tagBits encode tagEncode treeOr
      (fun w => ((Fintype.card Remaining - cfg.removed w.1 w.2 : ℕ) : ℝ))

/-- Concrete one-bit flooding removes the global-check implementation premise. -/
theorem concrete_expected_count (R : ℕ) (hG : cfg.graph.Connected)
    (hR : ∀ v, cfg.graph.dist cfg.source v ≤ R) :
    (code cfg bits tagBits encode tagEncode (BooleanFlood.program V R)).expect cfg.graph
      (NodePhaseContract.initial cfg) (fun out => (NodePhaseSemantics.count cfg out : ℝ)) =
      cfg.law.expect (fun w => ((Fintype.card Remaining - cfg.removed w.1 w.2 : ℕ) : ℝ)) :=
  expected_count cfg bits tagBits encode tagEncode (BooleanFlood.program V R)
    (BooleanFlood.correct cfg.graph hG cfg.source R hR)

/-- The actual distributed phase contracts the expected number of active
non-source vertices whenever its current remaining set admits the packing. -/
theorem contraction {Index : Type*} [Fintype Index]
    (P : PathComparator.Family cfg.graph Index)
    (hpath : ∀ i, (P.walk i).IsPath)
    (hlength : ∀ i, (P.walk i).length ≤ cfg.H)
    (hcongestion : ∀ e, P.congestion e ≤ 4)
    (hmany : ∀ v, cfg.r ≤ P.incidentCount (cfg.embed v))
    (hdifferent : ∀ i, P.start i ≠ P.finish i)
    (hvertices : ∀ i, (P.start i = cfg.source ∨ ∃ v, cfg.embed v = P.start i) ∧
      (P.finish i = cfg.source ∨ ∃ v, cfg.embed v = P.finish i))
    (R : ℕ) (hG : cfg.graph.Connected) (hR : ∀ v, cfg.graph.dist cfg.source v ≤ R) :
    (code cfg bits tagBits encode tagEncode (BooleanFlood.program V R)).expect cfg.graph
      (NodePhaseContract.initial cfg) (fun out => (NodePhaseSemantics.count cfg out : ℝ)) ≤
      (31/32) * Fintype.card Remaining := by
  rw [concrete_expected_count cfg bits tagBits encode tagEncode R hG hR]
  exact cfg.contraction_from_packing P hpath hlength hcongestion hmany hdifferent hvertices

end
end Congest.NodePhaseExpectation
