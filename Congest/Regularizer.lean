import Mathlib

/-!
Scalar inequalities for the regularizer in Appendix C.
These are proved for the real logarithm; no entropy inequality is axiomatized.
-/

open Real Set

namespace Congest.Regularizer

noncomputable def kl (a b : ℝ) : ℝ := a * (log a - log b) - a + b

theorem kl_eq_paper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    kl a b = a * log (a / b) - a + b := by
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  rfl

@[simp] theorem kl_self (a : ℝ) : kl a a = 0 := by simp [kl]

theorem hasDerivAt_kl {a b : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x => kl x b) (log a - log b) a := by
  convert (((hasDerivAt_id a).mul
    ((Real.hasDerivAt_log (ne_of_gt ha)).sub_const (log b))).sub
      (hasDerivAt_id a)).add_const b using 1
  simp [ha.ne']

theorem log_sub_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ (a - b) / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at h
  have hid : a / b - 1 = (a - b) / b := by field_simp
  rwa [hid] at h

theorem log_sub_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ log a - log b := by
  have h := log_sub_upper hb ha
  have hid : (b - a) / a = - ((a - b) / a) := by ring
  rw [hid] at h
  linarith

theorem kl_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ kl a b := by
  have h := (div_le_iff₀ ha).mp (log_sub_lower ha hb)
  dsimp [kl]
  nlinarith

/-- The quadratic KL bound, with any common upper bound on its arguments. -/
theorem kl_quadratic {a b M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haM : a ≤ M) (hbM : b ≤ M) :
    (a - b)^2 / (2 * M) ≤ kl a b := by
  have hM : 0 < M := lt_of_lt_of_le ha haM
  let f : ℝ → ℝ := fun x => kl x b - (x - b)^2 / (2 * M)
  have hderiv : ∀ x, 0 < x →
      HasDerivAt f (log x - log b - (x - b) / M) x := by
    intro x hx
    convert (hasDerivAt_kl (b := b) hx).sub
      ((((hasDerivAt_id x).sub_const b).pow 2).div_const (2*M)) using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp
  have hfb : f b = 0 := by simp [f]
  by_cases hba : b ≤ a
  · have hfcont : ContinuousOn f (Icc b a) := by
      intro x hx
      exact (hderiv x (lt_of_lt_of_le hb hx.1)).continuousAt.continuousWithinAt
    have hmono : MonotoneOn f (Icc b a) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hfcont
      · intro x hx
        have hx' := interior_subset hx
        exact (hderiv x (lt_of_lt_of_le hb hx'.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le hb hx'.1
        rw [(hderiv x hxpos).deriv]
        have hlog := log_sub_lower hxpos hb
        have hdiv : (x-b)/M ≤ (x-b)/x :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hx'.1) hxpos (hx'.2.trans haM)
        linarith
    have h := hmono (left_mem_Icc.mpr hba) (right_mem_Icc.mpr hba) hba
    rw [hfb] at h
    dsimp [f] at h
    linarith
  · have hab : a ≤ b := le_of_not_ge hba
    have hfcont : ContinuousOn f (Icc a b) := by
      intro x hx
      exact (hderiv x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hanti : AntitoneOn f (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hfcont
      · intro x hx
        have hx' := interior_subset hx
        exact (hderiv x (lt_of_lt_of_le ha hx'.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le ha hx'.1
        rw [(hderiv x hxpos).deriv]
        have hlog := log_sub_upper hxpos hb
        have hdiv : (x-b)/b ≤ (x-b)/M := by
          have hd := div_le_div_of_nonneg_left (sub_nonneg.mpr hx'.2) hb hbM
          have h1 : (b-x)/M = -((x-b)/M) := by ring
          have h2 : (b-x)/b = -((x-b)/b) := by ring
          rw [h1, h2] at hd
          linarith
        linarith
    have h := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    rw [hfb] at h
    dsimp [f] at h
    linarith

/-- Lemma C.7(i). -/
theorem kl_quadratic_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)^2 / (2 * max a b) ≤ kl a b :=
  kl_quadratic ha hb (le_max_left _ _) (le_max_right _ _)

/-- KL decreases in its first argument up to the second argument. -/
theorem kl_antitone {b : ℝ} (hb : 0 < b) : AntitoneOn (fun a => kl a b) (Ioc 0 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · intro x hx
    exact (hasDerivAt_kl hx.1).continuousAt.continuousWithinAt
  · intro x hx
    exact (hasDerivAt_kl (b := b) (interior_subset hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hasDerivAt_kl (b := b) hx'.1).deriv]
    exact sub_nonpos.mpr (Real.log_le_log hx'.1 hx'.2)

/-- Lemma C.7(ii), with the paper's constant 2/5. -/
theorem kl_small {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b/4) :
    (2/5 : ℝ) * b ≤ kl a b := by
  have hb4 : 0 < b/4 := by positivity
  have hmono := kl_antitone hb
    (show a ∈ Ioc 0 b from ⟨ha, by linarith⟩)
    (show b/4 ∈ Ioc 0 b from ⟨hb4, by linarith⟩) hab
  have hl4 : log (4:ℝ) < (7/5 : ℝ) := by
    have hlog := Real.log_two_lt_d9
    have heq : log (4:ℝ) = 2 * log 2 := by
      convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
    linarith
  have hformula : kl (b/4) b = b * (3/4 - log 4 /4) := by
    simp only [kl, Real.log_div (ne_of_gt hb) (by norm_num : (4:ℝ) ≠ 0)]
    ring
  change kl (b/4) b ≤ kl a b at hmono
  rw [hformula] at hmono
  nlinarith

/-- Lemma C.7(iii). -/
theorem kl_large {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : exp 2 * b ≤ a) : a-b ≤ kl a b := by
  have hratio : exp 2 ≤ a/b := (le_div_iff₀ hb).mpr hab
  have hl := Real.log_le_log (Real.exp_pos 2) hratio
  rw [Real.log_exp, Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hl
  dsimp [kl]
  nlinarith

noncomputable def psi (ν x y : ℝ) : ℝ := x*y^2/2 + 16*x*(log x-log ν)

noncomputable def gradX (ν x y : ℝ) : ℝ := y^2/2 + 16*(log x-log ν+1)

noncomputable def gradY (x y : ℝ) : ℝ := x*y

noncomputable def divergence (x y x' y' : ℝ) : ℝ :=
  16*kl x' x + x'/2*(y'-y)^2 + y*(y'-y)*(x'-x)

/-- Lemma C.6, including its connection to the explicit function and gradient. -/
theorem bregman_formula (ν x y x' y' : ℝ) :
    psi ν x' y' - psi ν x y - gradX ν x y * (x'-x) - gradY x y * (y'-y) =
      divergence x y x' y' := by
  unfold psi gradX gradY divergence kl
  ring

theorem young_absolute {a u v : ℝ} (ha : 0 < a) :
    |u*v| ≤ u^2/a + a/4*v^2 := by
  have hid : a*(u^2/a) = u^2 := mul_div_cancel₀ _ (ne_of_gt ha)
  apply abs_le.mpr
  constructor
  · have hsq := sq_nonneg (u+a*v/2)
    nlinarith
  · have hsq := sq_nonneg (u-a*v/2)
    nlinarith

theorem entropy_controls_product {x x' y y' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    |(x'-x)*(y'-y)| ≤ 8*kl x' x + x'/4*(y'-y)^2 := by
  by_cases hc : x/4 ≤ x'
  · have hquad := kl_quadratic hx' hx
      (show x' ≤ 4*x' by linarith) (show x ≤ 4*x' by linarith)
    have hk : (x'-x)^2/x' ≤ 8*kl x' x := by
      apply (div_le_iff₀ hx').mpr
      have hq := (div_le_iff₀ (show 0 < 2*(4*x') by positivity)).mp hquad
      nlinarith
    have hyoung := young_absolute (u := x'-x) (v := y'-y) hx'
    linarith
  · have hsmall := kl_small hx' hx (le_of_not_ge hc)
    have hdy : |y'-y| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have hdx : |x'-x| = x-x' := by
      rw [abs_of_nonpos (show x'-x ≤ 0 by linarith)]
      ring
    have hprod : |(x'-x)*(y'-y)| ≤ 2*(x-x') := by
      rw [abs_mul, hdx]
      nlinarith
    have hsq : 0 ≤ x'/4*(y'-y)^2 := by positivity
    nlinarith

/-- The full lower bound in Lemma C.8. -/
theorem divergence_lower {x x' y y' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    8*kl x' x + x'/4*(y'-y)^2 ≤ divergence x y x' y' := by
  have hp := entropy_controls_product hx hx' hy hy'
  have hcross : |y*(y'-y)*(x'-x)| ≤ |(x'-x)*(y'-y)| := by
    calc
      |y*(y'-y)*(x'-x)| = |y| * |(x'-x)*(y'-y)| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ 1 * |(x'-x)*(y'-y)| :=
        mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      _ = _ := one_mul _
  have h := neg_abs_le (y*(y'-y)*(x'-x))
  unfold divergence
  linarith

theorem divergence_nonneg {x x' y y' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    0 ≤ divergence x y x' y' := by
  have hk := kl_nonneg hx' hx
  have hs : 0 ≤ x'/4*(y'-y)^2 := by positivity
  have hd := divergence_lower hx hx' hy hy'
  linarith

/-- A first-order support inequality for the exact regularizer. -/
theorem psi_support {ν x x' y y' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    psi ν x y + gradX ν x y*(x'-x) + gradY x y*(y'-y) ≤ psi ν x' y' := by
  have h := divergence_nonneg hx hx' hy hy'
  rw [← bregman_formula ν x y x' y'] at h
  linarith

noncomputable def energy (x y x' y' : ℝ) : ℝ :=
  16*kl x' x + x'/2*(y'-y)^2

theorem energy_nonneg {x y x' y' : ℝ} (hx : 0 < x) (hx' : 0 < x') :
    0 ≤ energy x y x' y' := by
  unfold energy
  have h := kl_nonneg hx' hx
  positivity

theorem energy_le_two_divergence {x y x' y' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    energy x y x' y' ≤ 2 * divergence x y x' y' := by
  have h := divergence_lower hx hx' hy hy'
  unfold energy
  linarith

theorem product_young {a u v : ℝ} (ha : 0 < a) :
    |u| * |v| ≤ u^2/(2*a) + a/2*v^2 := by
  calc
    |u| * |v| = |u*v| := (abs_mul _ _).symm
    _ ≤ u^2/(2*a) + (2*a)/4*v^2 := young_absolute (by positivity)
    _ = u^2/(2*a) + a/2*v^2 := by ring

theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have he : Real.exp 2 = (Real.exp 1)^2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    ring
  have hp := Real.exp_pos 1
  rw [he]
  nlinarith

/-- The second cross term in C.9, with the paper's bound. -/
theorem cross_second {x x' x'' y y' y'' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hx'' : 0 < x'')
    (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    |y'-y| * |x'-x''| ≤ energy x y x' y' + (1/2:ℝ)*energy x' y' x'' y'' := by
  have hkl := kl_nonneg hx' hx
  have hkl' := kl_nonneg hx'' hx'
  have hs : 0 ≤ x''/2*(y''-y')^2 := by positivity
  by_cases hc : x'' ≤ 8*x'
  · have hk := kl_quadratic hx'' hx'
      hc (show x' ≤ 8*x' by linarith)
    have hq := (div_le_iff₀ (show 0 < 2*(8*x') by positivity)).mp hk
    have hd : (x'-x'')^2/(2*x') ≤ 8*kl x'' x' := by
      apply (div_le_iff₀ (show 0 < 2*x' by positivity)).mpr
      nlinarith
    have h := product_young (u := x'-x'') (v := y'-y) hx'
    unfold energy
    nlinarith
  · have hc' : exp 2*x' ≤ x'' := by
      have he := mul_lt_mul_of_pos_right exp_two_lt_eight hx'
      linarith
    have hk := kl_large hx'' hx' hc'
    have hdy : |y'-y| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have hdx : |x'-x''| = x''-x' := by rw [abs_of_nonpos (by linarith)]; ring
    rw [hdx]
    have hprod : |y'-y| * (x''-x') ≤ 2*(x''-x') := by
      exact mul_le_mul_of_nonneg_right hdy (by linarith)
    have hs' : 0 ≤ x'/2*(y'-y)^2 := by positivity
    unfold energy
    nlinarith

/-- The first cross term in C.9. -/
theorem cross_first {x x' x'' y y' y'' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hx'' : 0 < x'')
    (hy' : |y'| ≤ 1) (hy'' : |y''| ≤ 1) :
    |x'-x| * |y'-y''| ≤ energy x y x' y' + (9/4:ℝ)*energy x' y' x'' y'' := by
  have hkl := kl_nonneg hx' hx
  have hkl' := kl_nonneg hx'' hx'
  have hs : 0 ≤ x''/2*(y''-y')^2 := by positivity
  have hs' : 0 ≤ x'/2*(y'-y)^2 := by positivity
  have hdy : |y'-y''| ≤ 2 := (abs_sub _ _).trans (by linarith)
  by_cases hc : 4*x' < x
  · have hk := kl_small hx' hx (by linarith)
    have hdx : |x'-x| = x-x' := by rw [abs_of_nonpos (by linarith)]; ring
    rw [hdx]
    have hprod : (x-x')*|y'-y''| ≤ 2*x := by nlinarith
    unfold energy
    nlinarith
  · by_cases hc' : x'/4 ≤ x''
    · have hk := kl_quadratic hx' hx
        (show x' ≤ 16*x'' by linarith) (show x ≤ 16*x'' by linarith)
      have hq := (div_le_iff₀ (show 0 < 2*(16*x'') by positivity)).mp hk
      have hd : (x'-x)^2/(2*x'') ≤ 16*kl x' x := by
        apply (div_le_iff₀ (show 0 < 2*x'' by positivity)).mpr
        nlinarith
      have h := product_young (u := x'-x) (v := y'-y'') hx''
      unfold energy
      nlinarith
    · have hk := kl_small hx'' hx' (by linarith)
      have hdx : |x'-x| ≤ 4*x' := by
        apply abs_le.mpr
        constructor <;> linarith
      have hprod : |x'-x| * |y'-y''| ≤ 8*x' := by
        nlinarith [abs_nonneg (x'-x)]
      unfold energy
      nlinarith

/-- Lemma C.9 for the actual logarithmic regularizer. -/
theorem three_point_scalar {x x' x'' y y' y'' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hx'' : 0 < x'')
    (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) (hy'' : |y''| ≤ 1) :
    |x'-x| * |y'-y''| + |y'-y| * |x'-x''| ≤
      3*(energy x y x' y' + energy x' y' x'' y'') := by
  have h1 := cross_first (y := y) hx hx' hx'' hy' hy''
  have h2 := cross_second (y'' := y'') hx hx' hx'' hy hy'
  have hp := energy_nonneg (y := y) (y' := y') hx hx'
  have hq := energy_nonneg (y := y') (y' := y'') hx' hx''
  linarith

theorem scalar_relative_lipschitz {x x' x'' y y' y'' : ℝ}
    (hx : 0 < x) (hx' : 0 < x') (hx'' : 0 < x'')
    (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) (hy'' : |y''| ≤ 1) :
    |(y'-y)*(x'-x'') - (x'-x)*(y'-y'')| ≤
      6 * (divergence x y x' y' + divergence x' y' x'' y'') := by
  have h := three_point_scalar hx hx' hx'' hy hy' hy''
  have hP := energy_le_two_divergence hx hx' hy hy'
  have hQ := energy_le_two_divergence hx' hx'' hy' hy''
  have habs := abs_sub ((y'-y)*(x'-x'')) ((x'-x)*(y'-y''))
  rw [abs_mul, abs_mul] at habs
  linarith

def scalarDomain : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ |p.2| ≤ 1}

theorem scalarDomain_convex : Convex ℝ scalarDomain := by
  intro p hp q hq a b ha hb hab
  change 0 < a*p.1+b*q.1 ∧ |a*p.2+b*q.2| ≤ 1
  constructor
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hq.1
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hp' := mul_pos hap hp.1
      have hq' := mul_nonneg hb (le_of_lt hq.1)
      linarith
  · have h1 := mul_le_mul_of_nonneg_left hp.2 ha
    have h2 := mul_le_mul_of_nonneg_left hq.2 hb
    have h := abs_add_le (a*p.2) (b*q.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    linarith

/-- Actual convexity of the scalar function, rather than a convexity assumption. -/
theorem psi_convex (ν : ℝ) : ConvexOn ℝ scalarDomain (fun p => psi ν p.1 p.2) := by
  refine ⟨scalarDomain_convex, ?_⟩
  intro p hp q hq a b ha hb hab
  let z : ℝ × ℝ := a • p + b • q
  have hz : z ∈ scalarDomain := scalarDomain_convex hp hq ha hb hab
  have h1 := psi_support (ν := ν) hz.1 hp.1 hz.2 hp.2
  have h2 := psi_support (ν := ν) hz.1 hq.1 hz.2 hq.2
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  have hzero1 : a*(p.1-z.1) + b*(q.1-z.1) = 0 := by
    change a*(p.1-(a*p.1+b*q.1)) + b*(q.1-(a*p.1+b*q.1)) = 0
    calc
      _ = (a*p.1+b*q.1)*(1-(a+b)) := by ring
      _ = 0 := by rw [hab]; ring
  have hzero2 : a*(p.2-z.2) + b*(q.2-z.2) = 0 := by
    change a*(p.2-(a*p.2+b*q.2)) + b*(q.2-(a*p.2+b*q.2)) = 0
    calc
      _ = (a*p.2+b*q.2)*(1-(a+b)) := by ring
      _ = 0 := by rw [hab]; ring
  have hc1 : a*gradX ν z.1 z.2*(p.1-z.1) + b*gradX ν z.1 z.2*(q.1-z.1) = 0 := by
    linear_combination gradX ν z.1 z.2 * hzero1
  have hc2 : a*gradY z.1 z.2*(p.2-z.2) + b*gradY z.1 z.2*(q.2-z.2) = 0 := by
    linear_combination gradY z.1 z.2 * hzero2
  change psi ν z.1 z.2 ≤ a*psi ν p.1 p.2 + b*psi ν q.1 q.2
  have hc0 : a*psi ν z.1 z.2 + b*psi ν z.1 z.2 = psi ν z.1 z.2 := by
    rw [← add_mul, hab, one_mul]
  nlinarith

section Matrix

open Finset
variable {V J : Type*} [Fintype V] [Fintype J]

noncomputable def regularizer (ν : ℝ) (A : V → J → ℝ) (x : J → ℝ) (y : V → ℝ) : ℝ :=
  6 * ∑ v, ∑ j, |A v j| * psi ν (x j) (y v)

noncomputable def regularizerDivergence (A : V → J → ℝ)
    (x : J → ℝ) (y : V → ℝ) (x' : J → ℝ) (y' : V → ℝ) : ℝ :=
  6 * ∑ v, ∑ j, |A v j| * divergence (x j) (y v) (x' j) (y' v)

theorem regularizerDivergence_nonneg (A : V → J → ℝ)
    {x x' : J → ℝ} {y y' : V → ℝ}
    (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j)
    (hy : ∀ v, |y v| ≤ 1) (hy' : ∀ v, |y' v| ≤ 1) :
    0 ≤ regularizerDivergence A x y x' y' := by
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro j _
  exact mul_nonneg (abs_nonneg _) (divergence_nonneg (hx j) (hx' j) (hy v) (hy' v))

/-- Lemma C.10, summed over actual matrix entries. For the paper's incidence
matrix the weights |A v j| are one on incidences and zero elsewhere. -/
theorem matrix_relative_lipschitz (A : V → J → ℝ)
    {x x' x'' : J → ℝ} {y y' y'' : V → ℝ}
    (hx : ∀ j, 0 < x j) (hx' : ∀ j, 0 < x' j) (hx'' : ∀ j, 0 < x'' j)
    (hy : ∀ v, |y v| ≤ 1) (hy' : ∀ v, |y' v| ≤ 1) (hy'' : ∀ v, |y'' v| ≤ 1) :
    (∑ v, ∑ j, A v j * ((y' v-y v)*(x' j-x'' j) - (x' j-x j)*(y' v-y'' v))) ≤
      regularizerDivergence A x y x' y' + regularizerDivergence A x' y' x'' y'' := by
  calc
    _ ≤ ∑ v, ∑ j, |A v j| *
        (6*(divergence (x j) (y v) (x' j) (y' v) +
          divergence (x' j) (y' v) (x'' j) (y'' v))) := by
      apply sum_le_sum
      intro v _
      apply sum_le_sum
      intro j _
      have h := scalar_relative_lipschitz (hx j) (hx' j) (hx'' j) (hy v) (hy' v) (hy'' v)
      calc
        _ ≤ |A v j * ((y' v-y v)*(x' j-x'' j) - (x' j-x j)*(y' v-y'' v))| := le_abs_self _
        _ = |A v j| * |(y' v-y v)*(x' j-x'' j) - (x' j-x j)*(y' v-y'' v)| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by
      unfold regularizerDivergence
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

end Matrix

end Congest.Regularizer
