import Congest.TerminalProjectionAssemble
import Congest.TerminalProjectionComponents
import Congest.PrefixDecomposition

/-! Apply the finite decomposition to a generic lifted root-path family. -/
namespace Congest.TerminalProjection

open PathComparator
noncomputable section
universe u v
variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {I : Type u} [Fintype I] [DecidableEq I] {source : V} {T : ℕ}

/-- A lifted root family yields a simple terminal path packing without
any additional combinatorial hypothesis. -/
theorem complete_packing (L : LiftData G I source T) (hT : 0 < T)
    (W : Finset V) (hsource : source ∈ W) (r : ℕ)
    (horigin : ∀ i, L.origin i ∈ W)
    (hcount : ∀ v ∈ W, v ≠ source → Fintype.card {i // L.origin i = v} = r) :
    ∃ M : ℕ, ∃ P : Family G (Fin M),
      (∀ i, (P.walk i).IsPath) ∧ (∀ i, (P.walk i).length ≤ 4*T) ∧
      (∀ e, P.congestion e ≤ 4) ∧
      (∀ v ∈ W, v ≠ source → r ≤ P.incidentCount v) ∧
      (∀ i, P.start i ≠ P.finish i) ∧
      (∀ i, P.start i ∈ W ∧ P.finish i ∈ W) := by
  obtain ⟨state,hlive⟩ := L.system.exists_decomposition
  let routes : ∀ c ∈ state.components, ComponentRoutes L state.ends c :=
    fun c hc => Classical.choice (componentRoutes L hT state.ends c (state.valid c hc))
  exact assemble_packing L state routes hlive W hsource r horigin hcount

end
end Congest.TerminalProjection
