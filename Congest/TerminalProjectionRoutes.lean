import Congest.TerminalProjectionDefs
import Congest.TerminalProjectionOrder

namespace Congest.TerminalProjection

open scoped BigOperators
universe u v
variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {I : Type u} [DecidableEq I] {source : V} {T : ℕ}

/-- The actual graph routes projected from one finished prefix component. -/
structure ComponentRoutes (L : LiftData G I source T) (ends : L.system.PrefixEnd)
    (c : PrefixSystem.Component I (Atom I V)) where
  finish : c.indices → V
  walk : ∀ i, G.Walk (L.origin i.val) (finish i)
  destination : ∀ i, finish i = source ∨ ∃ j ∈ c.indices, finish i = L.origin j
  distinct : ∀ i, L.origin i.val ≠ finish i
  length : ∀ i, (walk i).length ≤ 4 * T
  support : ∀ i e, e ∈ (walk i).edges → Atom.edge e ∈ c.support L.system ends
  congestion : ∀ e, (∑ i, if e ∈ (walk i).edges then (1 : ℕ) else 0) ≤ 4

end Congest.TerminalProjection
