import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Group.Abs

/-! Finite temporal-cut definitions. No result about cuts or paths is
assumed. An edge is represented once, using the supplied linear order. -/

namespace Congest.TemporalCuts

open scoped BigOperators
universe u

variable {V : Type u} [Fintype V] [LinearOrder V]

abbrev UEdge (G : SimpleGraph V) :=
  { e : V × V // G.Adj e.1 e.2 ∧ e.1 < e.2 }

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def capacity (a : V → ℕ) : ℕ :=
  ∑ e : UEdge G, (Nat.dist (a e.val.1) (a e.val.2) - 1)

def Valid (s t : V) (T : ℕ) (a : V → ℕ) : Prop :=
  (∀ v, a v ≤ T + 1) ∧ a s = 0 ∧ a t = T + 1

def Values (s t : V) (T : ℕ) : Set ℕ :=
  { c | ∃ a : V → ℕ, Valid s t T a ∧ capacity G a = c }

noncomputable def cut (s t : V) (T : ℕ) : ℕ :=
  sInf (Values G s t T)

/-- Integer version of the cut inequality, convenient for integral
residual potentials. This is an ordinary property to be proved from `cut`. -/
def IntegerCutCondition (s t : V) (T k : ℕ) : Prop :=
  ∀ a : V → ℤ,
    (∀ v, 0 ≤ a v ∧ a v ≤ (T : ℤ) + 1) →
    a s = 0 → a t = (T : ℤ) + 1 →
    (k : ℤ) ≤ ∑ e : UEdge G, max (|a e.val.1 - a e.val.2| - 1) 0

end Congest.TemporalCuts
