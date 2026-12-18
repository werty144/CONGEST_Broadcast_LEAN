import Congest.Sampling

/-! Fresh independent attempts whose finite history types may differ. -/

namespace Congest.DependentProduct

open Sampling
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : I → Type*} [∀ i, Fintype (Ω i)]

def law (μ : ∀ i, Distribution (Ω i)) : Distribution (∀ i, Ω i) where
  weight ω := ∏ i, (μ i).weight (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (μ i).nonneg (ω i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [fun i => (μ i).total,Finset.prod_const_one]

theorem expect_product (μ : ∀ i, Distribution (Ω i)) (f : ∀ i, Ω i → ℝ) :
    (law μ).expect (fun ω => ∏ i, f i (ω i)) = ∏ i, (μ i).expect (f i) := by
  simp only [Distribution.expect,law,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x*f i x)).symm

theorem expect_coordinate (μ : ∀ i, Distribution (Ω i)) (i : I) (f : Ω i → ℝ) :
    (law μ).expect (fun ω => f (ω i)) = (μ i).expect f := by
  let g : ∀ j, Ω j → ℝ := fun j x => if h : j=i then f (h ▸ x) else 1
  have hp (ω : ∀ i, Ω i) : (∏ j, g j (ω j)) = f (ω i) := by
    dsimp only [g]
    rw [Fintype.prod_dite_eq']
  have he (j : I) : (μ j).expect (g j) = if j=i then (μ i).expect f else 1 := by
    by_cases h : j=i
    · subst j
      simp [g]
    · simp only [g,h,↓reduceDIte,if_false]
      exact (μ j).expect_const 1
  have h := expect_product μ g
  simp_rw [hp,he] at h
  simpa only [Finset.prod_ite_eq',Finset.mem_univ,if_true] using h

theorem positive_coordinate (μ : ∀ i, Distribution (Ω i)) (ω : ∀ i, Ω i)
    (hp : 0 < (law μ).weight ω) (i : I) : 0 < (μ i).weight (ω i) := by
  change 0 < ∏ j, (μ j).weight (ω j) at hp
  by_contra h
  have hz : (μ i).weight (ω i) = 0 := le_antisymm (not_lt.mp h) ((μ i).nonneg (ω i))
  have hprod : (∏ j, (μ j).weight (ω j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
  rw [hprod] at hp
  exact lt_irrefl _ hp

end
end Congest.DependentProduct
