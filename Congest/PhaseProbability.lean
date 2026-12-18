import Congest.Sampling

/-!
# Averaging one hierarchy phase over its coloring and token trajectories

The row, blue-endpoint, red-origin, and trajectory types may depend on the
coloring. Their finite dependent sum is an explicit probability space.
The threshold rule and rejection behavior are the definitions from Sampling.
-/

open scoped BigOperators

namespace Congest.Sampling.Distribution

noncomputable section
attribute [local instance] Classical.propDecidable

variable {C : Type*} [Fintype C]
variable {Ω : C → Type*} [∀ c, Fintype (Ω c)]

/-- First sample a color, then sample its color-dependent outcome space. -/
def sigma (colors : Distribution C) (K : ∀ c, Distribution (Ω c)) :
    Distribution (Σ c, Ω c) where
  weight w := colors.weight w.1 * (K w.1).weight w.2
  nonneg w := mul_nonneg (colors.nonneg w.1) ((K w.1).nonneg w.2)
  total := by
    simp only [Fintype.sum_sigma, ← Finset.mul_sum, fun c => (K c).total, mul_one]
    exact colors.total

theorem expect_sigma (colors : Distribution C) (K : ∀ c, Distribution (Ω c))
    (f : (Σ c, Ω c) → ℝ) :
    (colors.sigma K).expect f = colors.expect (fun c => (K c).expect (fun w => f ⟨c, w⟩)) := by
  simp only [expect, sigma, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

variable {O : C → Type*} [∀ c, Fintype (O c)]

/-- The complete probability calculation for one phase. The number of red
origins can depend on the coloring and need only be at most the current number
of non-source vertices. No assumption about independence of the rejection
event and token successes is made. -/
theorem phase_contraction (colors : Distribution C) (K : ∀ c, Distribution (Ω c))
    (S : ∀ c, Ω c → O c → ℝ) (accepted : ∀ c, Ω c → Prop) (r : ℝ) (n : ℕ)
    (X : C → ℝ) (hr : 0 < r) (hcard : ∀ c, Fintype.card (O c) ≤ n)
    (hbound : ∀ c ω o, S c ω o ≤ r)
    (hcolor : r * n / 4 ≤ colors.expect X)
    (htoken : ∀ c, X c / 2 ≤ (K c).expect (fun ω => ∑ o, S c ω o))
    (hfailure : ∀ c, (K c).expect (fun ω => if accepted c ω then 0 else 1) ≤ 1 / 32) :
    (colors.sigma K).expect (fun w =>
      ((n - removedCount (accepted w.1) (S w.1) r w.2 : ℕ) : ℝ)) ≤ (31 / 32) * n := by
  let μ := colors.sigma K
  let D : (Σ c, Ω c) → ℕ := fun w => removedCount (accepted w.1) (S w.1) r w.2
  let total : (Σ c, Ω c) → ℝ := fun w => ∑ o, S w.1 w.2 o
  let accept : (Σ c, Ω c) → Prop := fun w => accepted w.1 w.2
  have hgood (w : Σ c, Ω c) (hw : accept w) :
      total w ≤ r * (D w : ℝ) + r * n / 16 := by
    have hs := successful_count_le (accepted w.1) (S w.1) r hr.le (hbound w.1) w.2 hw
    have hc : (Fintype.card (O w.1) : ℝ) ≤ n := by exact_mod_cast hcard w.1
    have hm := mul_le_mul_of_nonneg_left hc hr.le
    change total w ≤ r * (D w : ℝ) + r * (Fintype.card (O w.1) : ℝ) / 16 at hs
    linarith
  have hbad (w : Σ c, Ω c) (_hw : ¬ accept w) : total w ≤ r * n := by
    have hc : (Fintype.card (O w.1) : ℝ) ≤ n := by exact_mod_cast hcard w.1
    calc
      total w ≤ ∑ _o : O w.1, r := Finset.sum_le_sum fun o _ => hbound w.1 w.2 o
      _ = r * Fintype.card (O w.1) := by simp [mul_comm]
      _ ≤ r * n := mul_le_mul_of_nonneg_left hc hr.le
  have hlower : r * n / 8 ≤ μ.expect total := by
    change r * n / 8 ≤ (colors.sigma K).expect _
    rw [expect_sigma]
    have h := colors.expect_mono htoken
    have heq : colors.expect (fun c => X c / 2) = colors.expect X / 2 := by
      simp only [expect, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    rw [heq] at h
    exact le_trans (by linarith) h
  have hfail : μ.expect (fun w => if accept w then 0 else 1) ≤ 1 / 32 := by
    change (colors.sigma K).expect _ ≤ 1 / 32
    rw [expect_sigma]
    have h := colors.expect_mono hfailure
    rwa [colors.expect_const] at h
  have hprogress : (n : ℝ) / 32 ≤ μ.expect (fun w => (D w : ℝ)) :=
    μ.capped_progress accept total (fun w => (D w : ℝ)) r n hr (by positivity)
      (fun _ => by positivity) hgood hbad hlower hfail
  have hDle (w : Σ c, Ω c) : D w ≤ n :=
    (Finset.card_filter_le _ _).trans (hcard w.1)
  have hremaining (w : Σ c, Ω c) : ((n - D w : ℕ) : ℝ) + (D w : ℝ) = n := by
    rw [Nat.cast_sub (hDle w)]
    ring
  have heq : μ.expect (fun w => ((n - D w : ℕ) : ℝ)) + μ.expect (fun w => (D w : ℝ)) = n := by
    rw [← μ.expect_add, funext hremaining, μ.expect_const]
  change μ.expect (fun w => ((n - D w : ℕ) : ℝ)) ≤ (31 / 32) * n
  linarith

end
end Congest.Sampling.Distribution
