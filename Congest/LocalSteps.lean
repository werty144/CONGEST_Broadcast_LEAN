import Congest.Regularizer

/-!
Clipped block responses and the contraction used in Appendix C.4.
The response in the x block is written in logarithmic coordinates.
-/

open Real Finset

namespace Congest.LocalSteps

noncomputable def clip (a b z : ℝ) : ℝ := min b (max a z)

theorem clip_mem {a b z : ℝ} (hab : a ≤ b) : a ≤ clip a b z ∧ clip a b z ≤ b := by
  exact ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩

theorem clip_eq {a b z : ℝ} (ha : a ≤ z) (hb : z ≤ b) : clip a b z = z := by
  simp [clip, max_eq_right ha, min_eq_right hb]

theorem clip_lipschitz (a b z z' : ℝ) : |clip a b z - clip a b z'| ≤ |z-z'| := by
  have h1 := abs_max_sub_max_le_max a z a z'
  have h2 := abs_min_sub_min_le_max b (max a z) b (max a z')
  have h1' : |max a z-max a z'| ≤ |z-z'| := by simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (z-z'))] using h1
  have h2' : |clip a b z-clip a b z'| ≤ |max a z-max a z'| := by simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (max a z-max a z'))] using h2
  exact h2'.trans h1'

theorem clip_projection {a b z u : ℝ} (hab : a ≤ b) (hu : a ≤ u ∧ u ≤ b) :
    (z - clip a b z) * (u - clip a b z) ≤ 0 := by
  by_cases hz : z ≤ a
  · have hc : clip a b z = a := by simp [clip, max_eq_left hz, min_eq_right hab]
    rw [hc]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hu.1)
  · by_cases hz' : b ≤ z
    · have hc : clip a b z = b := by
        simp [clip, max_eq_right (hab.trans hz'), min_eq_left hz']
      rw [hc]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz') (sub_nonpos.mpr hu.2)
    · rw [clip_eq (le_of_not_ge hz) (le_of_not_ge hz')]
      simp

theorem clip_projection_mono (f : ℝ → ℝ) (hf : Monotone f)
    {a b z u : ℝ} (hab : a ≤ b) (hu : a ≤ u ∧ u ≤ b) :
    (z - clip a b z) * (f u - f (clip a b z)) ≤ 0 := by
  by_cases hz : z ≤ a
  · have hc : clip a b z = a := by simp [clip, max_eq_left hz, min_eq_right hab]
    rw [hc]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr (hf hu.1))
  · by_cases hz' : b ≤ z
    · have hc : clip a b z = b := by
        simp [clip, max_eq_right (hab.trans hz'), min_eq_left hz']
      rw [hc]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz') (sub_nonpos.mpr (hf hu.2))
    · rw [clip_eq (le_of_not_ge hz) (le_of_not_ge hz')]
      simp

/-- Endpoint-preserving rounding can be absorbed in a perturbation of the signal. -/
theorem clip_perturb {a b z r : ℝ} (hab : a ≤ b) (hr : a ≤ r ∧ r ≤ b)
    (hleft : clip a b z = a → r = a)
    (hright : clip a b z = b → r = b) :
    clip a b (z + r - clip a b z) = r := by
  by_cases hz : z ≤ a
  · have hc : clip a b z = a := by simp [clip, max_eq_left hz, min_eq_right hab]
    have hr' := hleft hc
    rw [hr', hc]
    simpa using hc
  · by_cases hz' : b ≤ z
    · have hc : clip a b z = b := by
        simp [clip, max_eq_right (hab.trans hz'), min_eq_left hz']
      have hr' := hright hc
      rw [hr', hc]
      simpa using hc
    · rw [clip_eq (le_of_not_ge hz) (le_of_not_ge hz')]
      rw [show z+r-z = r by ring]
      exact clip_eq hr.1 hr.2

theorem clip_neg (z : ℝ) : clip (-1) 1 (-z) = - clip (-1) 1 z := by
  by_cases hz : z ≤ -1
  · have hc : clip (-1) 1 z = -1 := by simp [clip, max_eq_left hz]
    have hc' : clip (-1) 1 (-z) = 1 := by
      simp [clip, max_eq_right (by linarith : -1 ≤ -z), min_eq_left (by linarith : 1 ≤ -z)]
    rw [hc, hc']
    norm_num
  · by_cases hz' : 1 ≤ z
    · have hc : clip (-1) 1 z = 1 := by
        simp [clip, max_eq_right (by linarith : -1 ≤ z), min_eq_left hz']
      have hc' : clip (-1) 1 (-z) = -1 := by
        simp [clip, max_eq_left (by linarith : -z ≤ -1)]
      rw [hc, hc']
    · rw [clip_eq (by linarith : -1 ≤ z) (by linarith : z ≤ 1)]
      rw [clip_eq (by linarith : -1 ≤ -z) (by linarith : -z ≤ 1)]

theorem clipped_reciprocal_ordered {c u v : ℝ}
    (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v) :
    |clip (-1) 1 (c/u) - clip (-1) 1 (c/v)| ≤ log v-log u := by
  have hcu : -1 ≤ c/u := by linarith [div_nonneg hc hu.le]
  have hcv : -1 ≤ c/v := by linarith [div_nonneg hc hv.le]
  have hidu : clip (-1) 1 (c/u) = min 1 (c/u) := by simp [clip, max_eq_right hcu]
  have hidv : clip (-1) 1 (c/v) = min 1 (c/v) := by simp [clip, max_eq_right hcv]
  rw [hidu, hidv]
  have hratio : c/v ≤ c/u := div_le_div_of_nonneg_left hc hu huv
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left 1 hratio))]
  have hlog := Congest.Regularizer.log_sub_lower hv hu
  apply le_trans ?_ hlog
  by_cases hcase : c ≤ u
  · have h1 : c/u ≤ 1 := (div_le_one hu).mpr hcase
    have h2 : c/v ≤ 1 := (div_le_one hv).mpr (hcase.trans huv)
    rw [min_eq_right h1, min_eq_right h2]
    apply (le_div_iff₀ hv).mpr
    have hmul := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr huv)
    have heq : c/u*u = c := div_mul_cancel₀ _ (ne_of_gt hu)
    have heq' : c/v*v = c := div_mul_cancel₀ _ (ne_of_gt hv)
    nlinarith
  · have h1 : 1 ≤ c/u := (one_le_div hu).mpr (le_of_not_ge hcase)
    rw [min_eq_left h1]
    by_cases hcase' : c ≤ v
    · have h2 : c/v ≤ 1 := (div_le_one hv).mpr hcase'
      rw [min_eq_right h2]
      apply (le_div_iff₀ hv).mpr
      have heq : c/v*v = c := div_mul_cancel₀ _ (ne_of_gt hv)
      nlinarith
    · have h2 : 1 ≤ c/v := (one_le_div hv).mpr (le_of_not_ge hcase')
      rw [min_eq_left h2, sub_self]
      exact div_nonneg (sub_nonneg.mpr huv) (le_of_lt hv)

theorem clipped_reciprocal_nonneg {c u v : ℝ}
    (hc : 0 ≤ c) (hu : 0 < u) (hv : 0 < v) :
    |clip (-1) 1 (c/u) - clip (-1) 1 (c/v)| ≤ |log u-log v| := by
  rcases le_total u v with huv | hvu
  · have h := clipped_reciprocal_ordered hc hu hv huv
    have hlog : log u ≤ log v := log_le_log hu huv
    rw [abs_of_nonpos (sub_nonpos.mpr hlog)]
    linarith
  · have h := clipped_reciprocal_ordered hc hv hu hvu
    rw [abs_sub_comm] at h
    have hlog : log v ≤ log u := log_le_log hv hvu
    rwa [abs_of_nonneg (sub_nonneg.mpr hlog)]

/-- The clipped reciprocal is 1-Lipschitz in the logarithm of its positive denominator. -/
theorem clipped_reciprocal {c u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |clip (-1) 1 (c/u) - clip (-1) 1 (c/v)| ≤ |log u-log v| := by
  by_cases hc : 0 ≤ c
  · exact clipped_reciprocal_nonneg hc hu hv
  · have h := clipped_reciprocal_nonneg (c := -c) (by linarith) hu hv
    simp only [neg_div, clip_neg, neg_sub_neg, abs_sub_comm] at h
    exact h

theorem square_difference {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : |a-b| ≤ d) : |a^2-b^2| ≤ 2*d := by
  have hsum : |a+b| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hid : a^2-b^2 = (a-b)*(a+b) := by ring
  rw [hid, abs_mul]
  have hmul := mul_le_mul hd hsum (abs_nonneg _) (by linarith [abs_nonneg (a-b)] : 0 ≤ d)
  nlinarith

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Taking the logarithm of a positive weighted sum is nonexpansive in log coordinates. -/
theorem log_weighted_sum {w x x' : ι → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hx' : ∀ i, 0 < x' i)
    (hs : 0 < ∑ i, w i*x i) (hs' : 0 < ∑ i, w i*x' i)
    (hd : ∀ i, |log (x i)-log (x' i)| ≤ d) :
    |log (∑ i, w i*x i)-log (∑ i, w i*x' i)| ≤ d := by
  have bound : ∀ {u v : ι → ℝ}, (∀ i, 0 < u i) → (∀ i, 0 < v i) →
      (∀ i, log (u i)-log (v i) ≤ d) →
      (∑ i, w i*u i) ≤ exp d * (∑ i, w i*v i) := by
    intro u v hu hv hlog
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have h := Real.exp_le_exp.mpr (show log (u i) ≤ d+log (v i) by linarith [hlog i])
    rw [exp_log (hu i), exp_add, exp_log (hv i)] at h
    have hm := mul_le_mul_of_nonneg_left h (hw i)
    nlinarith
  have h1 := bound hx hx' (fun i => (abs_le.mp (hd i)).2)
  have h2 := bound hx' hx (fun i => by linarith [(abs_le.mp (hd i)).1])
  have hl1 := Real.log_le_log hs h1
  have hl2 := Real.log_le_log hs' h2
  rw [log_mul (ne_of_gt (exp_pos d)) (ne_of_gt hs'), log_exp] at hl1
  rw [log_mul (ne_of_gt (exp_pos d)) (ne_of_gt hs), log_exp] at hl2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def logX (ν U s : ℝ) (w y : ι → ℝ) : ℝ :=
  clip (log ν) (log U)
    (log ν + s/(96*(∑ i, w i)) - (∑ i, w i*(y i)^2)/(32*(∑ i, w i)) - 1)

noncomputable def X (ν U s : ℝ) (w y : ι → ℝ) : ℝ := exp (logX ν U s w y)

theorem X_mem {ν U s : ℝ} {w y : ι → ℝ} (hν : 0 < ν) (hU : ν ≤ U) :
    ν ≤ X ν U s w y ∧ X ν U s w y ≤ U := by
  have hUpos : 0 < U := hν.trans_le hU
  have hlog := Real.log_le_log hν hU
  have hc := clip_mem (z := log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1) hlog
  constructor
  · have h := exp_le_exp.mpr hc.1
    simpa [X, logX, exp_log hν] using h
  · have h := exp_le_exp.mpr hc.2
    simpa [X, logX, exp_log hUpos] using h

noncomputable def xGradient (ν : ℝ) (w y : ι → ℝ) (x : ℝ) : ℝ :=
  3*(∑ i, w i*(y i)^2) + 96*(∑ i, w i)*(log x-log ν+1)

/-- First-order optimality of the exact x-block response. -/
theorem X_stationarity {ν U s u : ℝ} {w y : ι → ℝ}
    (hν : 0 < ν) (hU : ν ≤ U) (hweight : 0 < ∑ i, w i) (hu : ν ≤ u ∧ u ≤ U) :
    (s-xGradient ν w y (X ν U s w y)) * (u-X ν U s w y) ≤ 0 := by
  have hupos : 0 < u := hν.trans_le hu.1
  have h := clip_projection_mono exp (fun _ _ h => exp_le_exp.mpr h)
    (z := log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1)
    (Real.log_le_log hν hU) ⟨Real.log_le_log hν hu.1, Real.log_le_log hupos hu.2⟩
  rw [exp_log hupos] at h
  have hid : s-xGradient ν w y (X ν U s w y) =
      96*(∑ i, w i)*((log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1)-
        logX ν U s w y) := by
    unfold xGradient X
    rw [log_exp]
    field_simp
    <;> ring
  rw [hid, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

theorem Y_stationarity {s σ u : ℝ} (hσ : 0 < σ) (hu : -1 ≤ u ∧ u ≤ 1) :
    (s-6*σ*clip (-1) 1 (s/(6*σ))) * (u-clip (-1) 1 (s/(6*σ))) ≤ 0 := by
  have h := clip_projection (z := s/(6*σ)) (by norm_num : (-1:ℝ) ≤ 1) hu
  have hid : s-6*σ*clip (-1) 1 (s/(6*σ)) =
      6*σ*(s/(6*σ)-clip (-1) 1 (s/(6*σ))) := by field_simp <;> ring
  rw [hid, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- The x-signal correction in Lemma C.14 makes the rounded point an exact response. -/
theorem corrected_X {ν U s r : ℝ} {w y y' : ι → ℝ}
    (hν : 0 < ν) (hU : ν ≤ U) (hweight : 0 < ∑ i, w i)
    (hr : ν ≤ r ∧ r ≤ U)
    (hleft : X ν U s w y = ν → r = ν)
    (hright : X ν U s w y = U → r = U) :
    X ν U (s + 96*(∑ i, w i)*(log r-log (X ν U s w y)) +
      3*∑ i, w i*((y' i)^2-(y i)^2)) w y' = r := by
  have hrpos : 0 < r := hν.trans_le hr.1
  let z := log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1
  have hz : log (X ν U s w y) = clip (log ν) (log U) z := by simp [X, logX, z]
  have hperturb := clip_perturb (z := z) (r := log r) (Real.log_le_log hν hU)
    ⟨Real.log_le_log hν hr.1, Real.log_le_log hrpos hr.2⟩
    (fun h => by
      have hx : X ν U s w y = ν := by
        have he := congrArg exp h
        simpa [X, logX, z, exp_log hν] using he
      rw [hleft hx])
    (fun h => by
      have hx : X ν U s w y = U := by
        have he := congrArg exp h
        simpa [X, logX, z, exp_log (hν.trans_le hU)] using he
      rw [hright hx])
  have hid : log ν+(s + 96*(∑ i, w i)*(log r-log (X ν U s w y)) +
      3*∑ i, w i*((y' i)^2-(y i)^2))/(96*∑ i, w i) -
      (∑ i, w i*(y' i)^2)/(32*∑ i, w i)-1 =
      z+log r-clip (log ν) (log U) z := by
    rw [← hz]
    dsimp [z]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    field_simp
    <;> ring
  unfold X logX at hid ⊢
  rw [hid, hperturb, exp_log hrpos]

theorem corrected_Y {s σ r : ℝ} (hσ : 0 < σ) (hr : -1 ≤ r ∧ r ≤ 1)
    (hleft : clip (-1) 1 (s/(6*σ)) = -1 → r = -1)
    (hright : clip (-1) 1 (s/(6*σ)) = 1 → r = 1) :
    clip (-1) 1 ((s+6*σ*(r-clip (-1) 1 (s/(6*σ))))/(6*σ)) = r := by
  have h := clip_perturb (z := s/(6*σ)) (by norm_num : (-1:ℝ) ≤ 1) hr hleft hright
  have hid : (s+6*σ*(r-clip (-1) 1 (s/(6*σ))))/(6*σ) =
      s/(6*σ)+r-clip (-1) 1 (s/(6*σ)) := by field_simp <;> ring
  rwa [hid]

/-- Lemma C.13(a) for the paper's K=6, beta=16. -/
theorem logX_contraction {ν U s d : ℝ} {w y y' : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hweight : 0 < ∑ i, w i)
    (hy : ∀ i, |y i| ≤ 1) (hy' : ∀ i, |y' i| ≤ 1)
    (hd : ∀ i, |y i-y' i| ≤ d) :
    |log (X ν U s w y) - log (X ν U s w y')| ≤ d/16 := by
  simp only [X, log_exp]
  have hsum : |(∑ i, w i*(y i)^2) - (∑ i, w i*(y' i)^2)| ≤ (∑ i, w i)*(2*d) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    calc
      _ ≤ ∑ i, |w i*(y i)^2 - w i*(y' i)^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (square_difference (hy i) (hy' i) (hd i)) (hw i)
  have hclip := clip_lipschitz (log ν) (log U)
    (log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1)
    (log ν+s/(96*∑ i, w i)-(∑ i, w i*(y' i)^2)/(32*∑ i, w i)-1)
  have heq : |(log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1) -
      (log ν+s/(96*∑ i, w i)-(∑ i, w i*(y' i)^2)/(32*∑ i, w i)-1)| =
      |(∑ i, w i*(y i)^2) - (∑ i, w i*(y' i)^2)|/(32*∑ i, w i) := by
    have hid : (log ν+s/(96*∑ i, w i)-(∑ i, w i*(y i)^2)/(32*∑ i, w i)-1) -
      (log ν+s/(96*∑ i, w i)-(∑ i, w i*(y' i)^2)/(32*∑ i, w i)-1) =
      -(((∑ i, w i*(y i)^2) - (∑ i, w i*(y' i)^2))/(32*∑ i, w i)) := by ring
    rw [hid, abs_neg, abs_div,
      abs_of_pos (show 0 < 32*∑ i, w i by positivity)]
  rw [heq] at hclip
  apply hclip.trans
  apply (div_le_iff₀ (show 0 < 32*∑ i, w i by positivity)).mpr
  nlinarith

/-- Lemma C.13(b). -/
theorem Y_contraction {c d : ℝ} {w x x' : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i) (hx' : ∀ i, 0 < x' i)
    (hs : 0 < ∑ i, w i*x i) (hs' : 0 < ∑ i, w i*x' i)
    (hd : ∀ i, |log (x i)-log (x' i)| ≤ d) :
    |clip (-1) 1 (c/(∑ i, w i*x i)) - clip (-1) 1 (c/(∑ i, w i*x' i))| ≤ d := by
  exact (clipped_reciprocal hs hs').trans (log_weighted_sum hw hx hx' hs hs' hd)

end Weighted

section Blocks

variable {V J : Type*} [Fintype V] [Fintype J]

theorem weighted_sum_pos {ι : Type*} [Fintype ι] {w x : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwpos : 0 < ∑ i, w i) (hx : ∀ i, 0 < x i) :
    0 < ∑ i, w i*x i := by
  obtain ⟨i, hi, hwi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hwpos
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hx i).le)
    ⟨i, hi, mul_pos hwi (hx i)⟩

noncomputable def blockX (ν : ℝ) (U sx : J → ℝ) (A : V → J → ℝ) (y : V → ℝ) : J → ℝ :=
  fun j => X ν (U j) (sx j) (fun v => |A v j|) y

noncomputable def blockY (sy : V → ℝ) (A : V → J → ℝ) (x : J → ℝ) : V → ℝ :=
  fun v => clip (-1) 1 (sy v/(6*∑ j, |A v j| * x j))

noncomputable def blockT (ν : ℝ) (U sx : J → ℝ) (sy : V → ℝ)
    (A : V → J → ℝ) (y : V → ℝ) : V → ℝ :=
  blockY sy A (blockX ν U sx A y)

theorem blockX_pos (ν : ℝ) (U sx : J → ℝ) (A : V → J → ℝ) (y : V → ℝ) (j : J) :
    0 < blockX ν U sx A y j := exp_pos _

theorem blockY_mem (sy : V → ℝ) (A : V → J → ℝ) (x : J → ℝ) (v : V) :
    |blockY sy A x v| ≤ 1 := by
  exact abs_le.mpr (clip_mem (by norm_num))

theorem blockY_contraction {sy : V → ℝ} {A : V → J → ℝ} {x x' : J → ℝ} {d : ℝ}
    (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j)
    (hd : ∀ j, |log (x j)-log (x' j)| ≤ d) (v : V) :
    |blockY sy A x v-blockY sy A x' v| ≤ d := by
  have hs := weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v) hx
  have hs' := weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v) hx'
  have h := Y_contraction (c := sy v/6) (fun j => abs_nonneg (A v j)) hx hx' hs hs' hd
  have heq : (sy v/6)/(∑ j, |A v j| * x j) = sy v/(6*∑ j, |A v j| * x j) := by ring
  have heq' : (sy v/6)/(∑ j, |A v j| * x' j) = sy v/(6*∑ j, |A v j| * x' j) := by ring
  rw [heq, heq'] at h
  exact h

/-- The contraction factor of the full exact alternating block response is 1/16. -/
theorem blockT_contraction {ν d : ℝ} {U sx : J → ℝ} {sy : V → ℝ} {A : V → J → ℝ}
    {y y' : V → ℝ}
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (hcol : ∀ j, 0 < ∑ v, |A v j|)
    (hy : ∀ v, |y v| ≤ 1) (hy' : ∀ v, |y' v| ≤ 1)
    (hd : ∀ v, |y v-y' v| ≤ d) (v : V) :
    |blockT ν U sx sy A y v-blockT ν U sx sy A y' v| ≤ d/16 := by
  apply blockY_contraction hrow (blockX_pos _ _ _ _ _) (blockX_pos _ _ _ _ _)
  intro j
  exact logX_contraction (fun v => abs_nonneg (A v j)) (hcol j) hy hy' hd

/-- A rounded alternating step differs from the exact map by at most 2 rho. -/
theorem rounded_block_error {ν ρ : ℝ} {U sx : J → ℝ} {sy : V → ℝ} {A : V → J → ℝ}
    {y rY : V → ℝ} {rX : J → ℝ}
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (hrX : ∀ j, 0 < rX j)
    (hxerror : ∀ j, |log (rX j)-log (blockX ν U sx A y j)| ≤ ρ)
    (hyerror : ∀ v, |rY v-blockY sy A rX v| ≤ ρ) (v : V) :
    |rY v-blockT ν U sx sy A y v| ≤ 2*ρ := by
  have h := blockY_contraction (sy := sy) hrow hrX (blockX_pos _ _ _ _ _) hxerror v
  have ht := abs_sub_le (rY v) (blockY sy A rX v) (blockT ν U sx sy A y v)
  change |blockY sy A rX v-blockT ν U sx sy A y v| ≤ ρ at h
  linarith [hyerror v]

end Blocks

end Congest.LocalSteps
