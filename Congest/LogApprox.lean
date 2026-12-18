import Mathlib

/-!
# A computable rational approximation to the real logarithm

The executable functions in this file use rational arithmetic and a terminating
search on a rational error bound. Their correctness for `Real.log` follows from
mathlib's explicit Taylor remainder estimate. No comparison of transcendental
real values is used by the algorithm.
-/

namespace Congest.LogApprox

open Finset Real

/-- Transform a positive rational to the interval (-1,1). -/
def ratio (a : ℚ) : ℚ := (a - 1) / (a + 1)

theorem ratio_abs_lt_one (a : ℚ) (ha : 0 < a) : |ratio a| < 1 := by
  unfold ratio
  rw [abs_lt]
  constructor
  · apply (lt_div_iff₀ (by linarith : (0 : ℚ) < a + 1)).2
    linarith
  · apply (div_lt_iff₀ (by linarith : (0 : ℚ) < a + 1)).2
    linarith

/-- A finite Mercator polynomial, evaluated with exact rational arithmetic. -/
def series (t : ℚ) (N : ℕ) : ℚ := ∑ i ∈ range N, t ^ (i + 1) / (i + 1)

/-- Twice the standard Taylor remainder bound. -/
def tail (t : ℚ) (N : ℕ) : ℚ := 2 * |t| ^ (N + 1) / (1 - |t|)

theorem exists_small_tail (t ε : ℚ) (ht : |t| < 1) (hε : 0 < ε) :
    ∃ N : ℕ, tail t N ≤ ε := by
  have hgap : (0 : ℚ) < 1 - |t| := sub_pos.mpr ht
  have htarget : (0 : ℚ) < ε * (1 - |t|) / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one htarget ht
  refine ⟨N, ?_⟩
  have hpow : |t| ^ (N + 1) ≤ |t| ^ N := by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg t) N)
    simpa only [mul_one] using h
  unfold tail
  apply (div_le_iff₀ (by linarith : (0 : ℚ) < 1 - |t|)).2
  linarith

/-- The least precision index meeting a decidable rational error bound. -/
def terms (a ε : ℚ) (ha : 0 < a) (hε : 0 < ε) : ℕ :=
  Nat.find (exists_small_tail (ratio a) ε (ratio_abs_lt_one a ha) hε)

/-- A terminating, computable rational approximation of log(a). -/
def approxLog (a ε : ℚ) (ha : 0 < a) (hε : 0 < ε) : ℚ :=
  series (ratio a) (terms a ε ha hε) - series (-ratio a) (terms a ε ha hε)

theorem terms_spec (a ε : ℚ) (ha : 0 < a) (hε : 0 < ε) :
    tail (ratio a) (terms a ε ha hε) ≤ ε :=
  Nat.find_spec (exists_small_tail (ratio a) ε (ratio_abs_lt_one a ha) hε)

theorem series_cast (t : ℚ) (N : ℕ) :
    (series t N : ℝ) = ∑ i ∈ range N, (t : ℝ) ^ (i + 1) / (i + 1) := by
  unfold series
  push_cast
  rfl

theorem log_ratio_identity (a : ℚ) (ha : 0 < a) :
    log (a : ℝ) = log (1 + (ratio a : ℝ)) - log (1 - (ratio a : ℝ)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ht : |(ratio a : ℝ)| < 1 := by exact_mod_cast ratio_abs_lt_one a ha
  have hminus : 0 < 1 - (ratio a : ℝ) := by linarith [(abs_lt.mp ht).2]
  have hplus : 0 < 1 + (ratio a : ℝ) := by linarith [(abs_lt.mp ht).1]
  have heq : (1 + (ratio a : ℝ)) / (1 - (ratio a : ℝ)) = (a : ℝ) := by
    apply (div_eq_iff (ne_of_gt hminus)).2
    unfold ratio
    push_cast
    field_simp
    ring
  rw [← heq, Real.log_div (ne_of_gt hplus) (ne_of_gt hminus)]

/-- The rational algorithm meets its requested absolute error for the actual
real logarithm. -/
theorem approxLog_correct (a ε : ℚ) (ha : 0 < a) (hε : 0 < ε) :
    |(approxLog a ε ha hε : ℝ) - log (a : ℝ)| ≤ (ε : ℝ) := by
  let t := ratio a
  let N := terms a ε ha hε
  have ht : |(t : ℝ)| < 1 := by exact_mod_cast ratio_abs_lt_one a ha
  have hneg : |-(t : ℝ)| < 1 := by simpa only [abs_neg] using ht
  have hminus := Real.abs_log_sub_add_sum_range_le ht N
  have hplus := Real.abs_log_sub_add_sum_range_le hneg N
  rw [← series_cast t N] at hminus
  have hplus' : |(series (-t) N : ℝ) + log (1 + (t : ℝ))| ≤
      |(t : ℝ)| ^ (N + 1) / (1 - |(t : ℝ)|) := by
    simpa only [series_cast, Rat.cast_neg, abs_neg, sub_neg_eq_add] using hplus
  have hlog := log_ratio_identity a ha
  have hid : (approxLog a ε ha hε : ℝ) - log (a : ℝ) =
      ((series t N : ℝ) + log (1 - (t : ℝ))) -
        ((series (-t) N : ℝ) + log (1 + (t : ℝ))) := by
    unfold approxLog
    push_cast
    rw [hlog]
    dsimp [t, N]
    ring
  rw [hid]
  have htri := abs_sub_le ((series t N : ℝ) + log (1 - (t : ℝ))) 0
    ((series (-t) N : ℝ) + log (1 + (t : ℝ)))
  simp only [sub_zero, zero_sub, abs_neg] at htri
  have htail : 2 * |(t : ℝ)| ^ (N + 1) / (1 - |(t : ℝ)|) ≤ (ε : ℝ) := by
    have hs := terms_spec a ε ha hε
    unfold tail at hs
    exact_mod_cast hs
  rw [mul_div_assoc] at htail
  linarith

end Congest.LogApprox
