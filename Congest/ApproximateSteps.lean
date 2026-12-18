import Congest.LocalSteps
import Congest.Optimization

/-!
Rounded alternating iteration, signal correction and the exact error budgets
of Lemma C.14. Rounding maps are specified explicitly by domain preservation,
endpoint preservation and coordinate error. Their finite-grid construction is
a separate part of the development.
-/

namespace Congest.ApproximateSteps

open Real Finset LocalSteps

noncomputable section

variable {V J : Type*} [Fintype V] [Fintype J]

structure Rounding (ν ρ : ℝ) (U : J → ℝ) where
  roundX : J → ℝ → ℝ
  roundY : V → ℝ → ℝ
  x_mem : ∀ j z, ν ≤ z ∧ z ≤ U j → ν ≤ roundX j z ∧ roundX j z ≤ U j
  y_mem : ∀ v z, |z| ≤ 1 → |roundY v z| ≤ 1
  x_error : ∀ j z, ν ≤ z ∧ z ≤ U j → |log (roundX j z)-log z| ≤ ρ
  y_error : ∀ v z, |z| ≤ 1 → |roundY v z-z| ≤ ρ
  x_left : ∀ j, roundX j ν = ν
  x_right : ∀ j, roundX j (U j) = U j
  y_left : ∀ v, roundY v (-1) = -1
  y_right : ∀ v, roundY v 1 = 1

def roundedX {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (A : V → J → ℝ) (y : V → ℝ) : J → ℝ :=
  fun j => R.roundX j (blockX ν U sx A y j)

def roundedT {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) (y : V → ℝ) : V → ℝ :=
  fun v => R.roundY v (blockY sy A (roundedX R sx A y) v)

def iterates {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) : ℕ → (V → ℝ)
  | 0 => 0
  | t+1 => roundedT R sx sy A (iterates R sx sy A t)

theorem roundedX_mem {ν ρ : ℝ} {U sx : J → ℝ} {A : V → J → ℝ}
    (R : Rounding (V := V) ν ρ U) (hν : 0 < ν) (hU : ∀ j, ν ≤ U j)
    (y : V → ℝ) (j : J) :
    ν ≤ roundedX R sx A y j ∧ roundedX R sx A y j ≤ U j :=
  R.x_mem j _ (X_mem hν (hU j))

theorem iterates_mem {ν ρ : ℝ} {U sx : J → ℝ} {sy : V → ℝ} {A : V → J → ℝ}
    (R : Rounding (V := V) ν ρ U) (t : ℕ) (v : V) :
    |iterates R sx sy A t v| ≤ 1 := by
  cases t with
  | zero => simp [iterates]
  | succ t => exact R.y_mem v _ (blockY_mem _ _ _ _)

theorem roundedT_error {ν ρ : ℝ} {U sx : J → ℝ} {sy : V → ℝ} {A : V → J → ℝ}
    (R : Rounding (V := V) ν ρ U) (hν : 0 < ν) (hU : ∀ j, ν ≤ U j)
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (y : V → ℝ) (v : V) :
    |roundedT R sx sy A y v - blockT ν U sx sy A y v| ≤ 2*ρ := by
  apply rounded_block_error (rX := roundedX R sx A y) hrow
  · intro j
    exact hν.trans_le (roundedX_mem (sx := sx) (A := A) R hν hU y j).1
  · intro j
    exact R.x_error j _ (X_mem hν (hU j))
  · intro v
    exact R.y_error v _ (blockY_mem _ _ _ _)

/-- Consecutive rounded iterates, with the exact paper constant five. -/
theorem iterates_difference {ν ρ : ℝ} {U sx : J → ℝ} {sy : V → ℝ} {A : V → J → ℝ}
    (R : Rounding (V := V) ν ρ U) (hν : 0 < ν) (hρ : 0 ≤ ρ) (hU : ∀ j, ν ≤ U j)
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (hcol : ∀ j, 0 < ∑ v, |A v j|) :
    ∀ t v, |iterates R sx sy A (t+1) v-iterates R sx sy A t v| ≤
      2*(1/(16:ℝ))^t + 5*ρ := by
  intro t
  induction t with
  | zero =>
    intro v
    have h := iterates_mem (sx := sx) (sy := sy) (A := A) R 1 v
    simpa [iterates, pow_zero] using (show |roundedT R sx sy A 0 v| ≤ 2+5*ρ by
      change |roundedT R sx sy A 0 v| ≤ 1 at h
      linarith)
  | succ t ih =>
    intro v
    let y := iterates R sx sy A t
    let y' := iterates R sx sy A (t+1)
    have h0 := roundedT_error (sx := sx) (sy := sy) R hν hU hrow y v
    have h1 := roundedT_error (sx := sx) (sy := sy) R hν hU hrow y' v
    have hc := blockT_contraction (ν := ν) (U := U) (sx := sx) (sy := sy)
      hrow hcol (iterates_mem R (t+1)) (iterates_mem R t) ih v
    have ht1 := abs_sub_le (roundedT R sx sy A y' v) (blockT ν U sx sy A y' v)
      (roundedT R sx sy A y v)
    have ht2 := abs_sub_le (blockT ν U sx sy A y' v) (blockT ν U sx sy A y v)
      (roundedT R sx sy A y v)
    have h0' : |blockT ν U sx sy A y v-roundedT R sx sy A y v| ≤ 2*ρ := by
      rwa [abs_sub_comm]
    change |roundedT R sx sy A y' v-roundedT R sx sy A y v| ≤ _
    change |blockT ν U sx sy A y' v-blockT ν U sx sy A y v| ≤ _ at hc
    rw [pow_succ]
    nlinarith

theorem weighted_square_difference {ι : Type*} [Fintype ι] {w y y' : ι → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, |y i| ≤ 1) (hy' : ∀ i, |y' i| ≤ 1)
    (hd : ∀ i, |y' i-y i| ≤ d) :
    |∑ i, w i*((y' i)^2-(y i)^2)| ≤ (∑ i, w i)*(2*d) := by
  calc
    _ ≤ ∑ i, |w i*((y' i)^2-(y i)^2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*(2*d) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (square_difference (hy' i) (hy i) (hd i)) (hw i)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem x_correction_bound {ι : Type*} [Fintype ι]
    {s r x ρ d : ℝ} {w y y' : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hweight : (∑ i, w i) ≤ 2)
    (hρ : 0 ≤ ρ) (hd0 : 0 ≤ d)
    (hx : |log r-log x| ≤ ρ)
    (hy : ∀ i, |y i| ≤ 1) (hy' : ∀ i, |y' i| ≤ 1)
    (hd : ∀ i, |y' i-y i| ≤ d) :
    |(s+96*(∑ i, w i)*(log r-log x)+3*∑ i, w i*((y' i)^2-(y i)^2))-s| ≤
      192*ρ+12*d := by
  have hn : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ => hw i)
  have hq := weighted_square_difference hw hy hy' hd
  have h1 := abs_add_le (96*(∑ i, w i)*(log r-log x))
    (3*∑ i, w i*((y' i)^2-(y i)^2))
  simp only [abs_mul, abs_of_nonneg hn] at h1
  norm_num at h1
  have hp := mul_le_mul_of_nonneg_left hx (show 0 ≤ 96*(∑ i, w i) by positivity)
  have hp' := mul_le_mul_of_nonneg_right hweight hρ
  have hq' := mul_le_mul_of_nonneg_right hweight hd0
  have hid : s+96*(∑ i, w i)*(log r-log x)+3*∑ i, w i*((y' i)^2-(y i)^2)-s =
      96*(∑ i, w i)*(log r-log x)+3*∑ i, w i*((y' i)^2-(y i)^2) := by ring
  rw [hid]
  nlinarith

theorem y_correction_bound {s σ r y ρ : ℝ} (hσ : 0 ≤ σ) (herror : |r-y| ≤ ρ) :
    |s+6*σ*(r-y)-s| ≤ 6*σ*ρ := by
  have hid : s+6*σ*(r-y)-s = 6*σ*(r-y) := by ring
  rw [hid, abs_mul, abs_of_nonneg (show 0 ≤ 6*σ by positivity)]
  exact mul_le_mul_of_nonneg_left herror (by positivity)

end

end Congest.ApproximateSteps
