import Congest.ShortSourcePaths
import Congest.TemporalCuts

namespace Congest.ShortSourcePaths

universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The temporal-cut definition of the broadcast lower-bound horizon
satisfies the short edge-disjoint source path theorem. -/
theorem sourcePaths_at_tau (hG : G.Connected) (source : V) (k : ℕ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card V) :
    ReferenceReduction.SourcePaths G source k (TemporalCuts.tau G source k) := by
  apply sourcePaths_of_integer_cut (TemporalCuts.tau_pos G hG source k hk hn)
  intro v hv
  exact TemporalCuts.integer_condition_of_le_cut G source v
    (TemporalCuts.tau G source k) k (TemporalCuts.tau_good G hG source k v hv)

end Congest.ShortSourcePaths
