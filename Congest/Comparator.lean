import Congest.Regularizer
import Congest.Optimization

/-!
# Floored path-comparator bounds

This file proves Lemma C.11 for a finite matrix whose column absolute sums are
at most two. Integral nonnegative comparator coordinates are represented by
natural numbers. All logarithmic and numerical estimates are proved in Lean.
-/

namespace Congest.Comparator

open Real Finset
open Congest.Regularizer
open CongestBroadcast.Optimization

noncomputable section

/-- The positive floor in Appendix C.1. -/
def nu (n : ℝ) : ℝ := 1 / (64 * n ^ 4)

theorem nu_pos {n : ℝ} (hn : 2 ≤ n) : 0 < nu n := by
  unfold nu
  positivity

theorem nu_le_one {n : ℝ} (hn : 2 ≤ n) : nu n ≤ 1 := by
  have hn1 : 1 ≤ n := by linarith
  have hn4 : 1 ≤ n ^ 4 := one_le_pow₀ hn1
  unfold nu
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * n ^ 4)).2
  nlinarith

theorem log_n_ge_two_thirds {n : ℝ} (hn : 2 ≤ n) : (2 / 3 : ℝ) ≤ log n := by
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn
  have htwo := Real.log_two_gt_d9
  linarith

/-- The exact logarithmic range bound used in C.11. -/
theorem log_capacity_over_floor {n : ℝ} (hn : 2 ≤ n) :
    log (4 * n / nu n) ≤ 13 * log n := by
  have hnpos : 0 < n := by linarith
  have hratio : 4 * n / nu n = 256 * n ^ 5 := by
    unfold nu
    field_simp
    ring
  rw [hratio, Real.log_mul (by norm_num : (256 : ℝ) ≠ 0) (ne_of_gt (pow_pos hnpos 5)),
    Real.log_pow]
  have h256 : log (256 : ℝ) = 8 * log 2 := by
    convert Real.log_pow (2 : ℝ) 8 using 1 <;> norm_num
  rw [h256]
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn
  norm_num
  linarith

/-- Cost of one scalar incidence after flooring a natural comparator. -/
theorem scalar_floored_cost
    {n : ℝ} (hn : 2 ≤ n) (k : ℕ) (hk : (k : ℝ) ≤ 4 * n)
    (y : ℝ) (hy : |y| ≤ 1) :
    6 * Regularizer.psi (nu n) (max (k : ℝ) (nu n)) y ≤
      (2505 / 2 : ℝ) * (k : ℝ) * log n + 3 * nu n := by
  have hνpos := nu_pos hn
  have hνone := nu_le_one hn
  have hy2 : y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one y).mpr hy
  have hlogn := log_n_ge_two_thirds hn
  by_cases hk0 : k = 0
  · subst k
    rw [Nat.cast_zero, max_eq_right (le_of_lt hνpos)]
    simp only [Regularizer.psi, sub_self, mul_zero, add_zero, zero_mul]
    nlinarith [mul_nonneg (le_of_lt hνpos) (sub_nonneg.mpr hy2)]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    have hkpos : (0 : ℝ) < k := by linarith
    rw [max_eq_left (hνone.trans hk1)]
    have hlogk : log (k : ℝ) - log (nu n) ≤ 13 * log n := by
      have hupper := Real.log_le_log hkpos hk
      have hcapacity := log_capacity_over_floor hn
      rw [Real.log_div (by positivity : 4 * n ≠ 0) (ne_of_gt hνpos)] at hcapacity
      linarith
    have hentropy := mul_le_mul_of_nonneg_left hlogk (show 0 ≤ 16 * (k : ℝ) by positivity)
    have hquad := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (k : ℝ) / 2 by positivity)
    have hcoefficient := mul_nonneg (show 0 ≤ (k : ℝ) by positivity)
      (show 0 ≤ 9 * log n - 6 by linarith)
    unfold Regularizer.psi
    nlinarith

/-- Cost of the positive floor in the regularizer, for m<=n^2. -/
theorem floor_regularizer_budget
    {n m : ℝ} (hn : 2 ≤ n) (hm : m ≤ n ^ 2) :
    6 * m * nu n ≤ 1 / 32 := by
  have hnpos : 0 < n := by linarith
  have hν := nu_pos hn
  have hreduce : 6 * n ^ 2 * nu n = 6 / (64 * n ^ 2) := by
    unfold nu
    field_simp
  calc
    6 * m * nu n ≤ 6 * n ^ 2 * nu n := by nlinarith
    _ = 6 / (64 * n ^ 2) := hreduce
    _ ≤ 1 / 32 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * n ^ 2)).2
      nlinarith

/-- Cost of the positive floor in the objective, for m<=n^2. -/
theorem floor_objective_budget
    {n m : ℝ} (hn : 2 ≤ n) (hm : m ≤ n ^ 2) :
    3 * m * nu n ≤ 3 / 256 := by
  have hnpos : 0 < n := by linarith
  have hν := nu_pos hn
  have hreduce : 3 * n ^ 2 * nu n = 3 / (64 * n ^ 2) := by
    unfold nu
    field_simp
  calc
    3 * m * nu n ≤ 3 * n ^ 2 * nu n := by nlinarith
    _ = 3 / (64 * n ^ 2) := hreduce
    _ ≤ 3 / 256 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * n ^ 2)).2
      nlinarith

section Matrix

variable {V J : Type*} [Fintype V] [Fintype J]

def floored (ν : ℝ) (x : J → ℕ) (j : J) : ℝ := max (x j : ℝ) ν

/-- Feasibility part of Lemma C.11. -/
theorem floored_feasible
    {n : ℝ} (hn : 2 ≤ n) (U : J → ℝ) (x : J → ℕ)
    (hU : ∀ j, 1 ≤ U j) (hx : ∀ j, (x j : ℝ) ≤ U j) :
    ∀ j, nu n ≤ floored (nu n) x j ∧ floored (nu n) x j ≤ U j := by
  intro j
  exact positive_floor_feasible _ _ _ (hx j) ((nu_le_one hn).trans (hU j))

/-- The regularizer bound in Lemma C.11, with the exact constant 2505. -/
theorem floored_comparator_regularizer
    {n : ℝ} (hn : 2 ≤ n) (A : V → J → ℝ) (x : J → ℕ) (y : V → ℝ)
    (hx : ∀ j, (x j : ℝ) ≤ 4 * n) (hy : ∀ v, |y v| ≤ 1)
    (hcolumn : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hcard : (Fintype.card J : ℝ) ≤ n ^ 2) :
    regularizer (nu n) A (floored (nu n) x) y ≤
      2505 * (∑ j, (x j : ℝ)) * log n + 1 / 32 := by
  have hνpos := nu_pos hn
  have hlogn := log_n_ge_two_thirds hn
  have hper : ∀ j, (∑ v, |A v j| * (6 * Regularizer.psi (nu n) (floored (nu n) x j) (y v))) ≤
      2505 * (x j : ℝ) * log n + 6 * nu n := by
    intro j
    let C : ℝ := (2505 / 2 : ℝ) * (x j : ℝ) * log n + 3 * nu n
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ ∑ v, |A v j| * C := by
        apply Finset.sum_le_sum
        intro v _hv
        exact mul_le_mul_of_nonneg_left (scalar_floored_cost hn (x j) (hx j) (y v) (hy v))
          (abs_nonneg _)
      _ = (∑ v, |A v j|) * C := by rw [Finset.sum_mul]
      _ ≤ 2 * C := mul_le_mul_of_nonneg_right (hcolumn j) hC
      _ = 2505 * (x j : ℝ) * log n + 6 * nu n := by dsimp [C]; ring
  have hsum : regularizer (nu n) A (floored (nu n) x) y ≤
      2505 * (∑ j, (x j : ℝ)) * log n + 6 * (Fintype.card J : ℝ) * nu n := by
    calc
      _ = ∑ j, ∑ v, |A v j| * (6 * Regularizer.psi (nu n) (floored (nu n) x j) (y v)) := by
        unfold regularizer
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _hj
        apply Finset.sum_congr rfl
        intro v _hv
        ring
      _ ≤ ∑ j, (2505 * (x j : ℝ) * log n + 6 * nu n) :=
        Finset.sum_le_sum (fun j _hj => hper j)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hbudget := floor_regularizer_budget hn hcard
  linarith

/-- The objective bound in Lemma C.11. -/
theorem floored_comparator_objective
    {n : ℝ} (hn : 2 ≤ n) (A : V → J → ℝ) (c : J → ℝ) (x : J → ℕ)
    (hcolumn : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hcost : ∀ j, |c j| ≤ 1)
    (hcard : (Fintype.card J : ℝ) ≤ n ^ 2) :
    objective A c (floored (nu n) x) ≤
      objective A c (fun j => (x j : ℝ)) + 3 / 256 := by
  have hdelta : ∀ j, |floored (nu n) x j - (x j : ℝ)| ≤ nu n := by
    intro j
    exact positive_floor_distance _ _ (Nat.cast_nonneg _) (le_of_lt (nu_pos hn))
  have hround := objective_rounding_bound A c (floored (nu n) x)
    (fun j => (x j : ℝ)) (nu n) hcolumn hcost hdelta
  have hbudget := floor_objective_budget hn hcard
  linarith

end Matrix

end
end Congest.Comparator
