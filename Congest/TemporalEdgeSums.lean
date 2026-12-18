import Congest.TemporalCutDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Congest.TemporalCuts

open scoped BigOperators
universe u v
variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev DEdge := { e : V × V // G.Adj e.1 e.2 }

/-- A directed edge is an undirected edge together with its orientation. -/
def orientationEquiv : UEdge G × Bool ≃ DEdge G where
  toFun eb := if eb.2 then ⟨eb.1.val, eb.1.property.1⟩
    else ⟨(eb.1.val.2, eb.1.val.1), G.symm eb.1.property.1⟩
  invFun e := if h : e.val.1 < e.val.2 then
      (⟨e.val, e.property, h⟩, true)
    else (⟨(e.val.2, e.val.1), G.symm e.property,
      lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (G.ne_of_adj e.property))⟩, false)
  left_inv := by
    rintro ⟨⟨⟨x,y⟩,hadj,hxy⟩,b⟩
    cases b <;> simp [hxy, not_lt_of_ge (le_of_lt hxy)]
  right_inv := by
    rintro ⟨⟨x,y⟩,hadj⟩
    by_cases hxy : x < y <;> simp [hxy]

theorem sum_directed {A : Type v} [AddCommMonoid A] (f : V → V → A) :
    (∑ e : DEdge G, f e.val.1 e.val.2) =
      ∑ e : UEdge G, (f e.val.1 e.val.2 + f e.val.2 e.val.1) := by
  rw [← (orientationEquiv G).sum_comp (fun e => f e.val.1 e.val.2)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp [Fintype.sum_bool, orientationEquiv]

theorem sum_pairs {A : Type v} [AddCommMonoid A] (f : V → V → A)
    (hzero : ∀ x y, ¬G.Adj x y → f x y = 0) :
    (∑ x, ∑ y, f x y) =
      ∑ e : UEdge G, (f e.val.1 e.val.2 + f e.val.2 e.val.1) := by
  rw [← sum_directed G f]
  rw [← Fintype.sum_prod_type (fun e : V × V => f e.1 e.2)]
  let edges : Finset (V × V) := Finset.univ.filter (fun e => G.Adj e.1 e.2)
  have hfilter : (∑ e ∈ edges, f e.1 e.2) = ∑ e : V × V, f e.1 e.2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ hnot
    have hn : ¬G.Adj e.1 e.2 := by
      simpa only [edges, Finset.mem_filter, Finset.mem_univ, true_and] using hnot
    exact hzero e.1 e.2 hn
  rw [← hfilter]
  exact Finset.sum_subtype edges (by intro e; simp [edges]) (fun e => f e.1 e.2)

end Congest.TemporalCuts
