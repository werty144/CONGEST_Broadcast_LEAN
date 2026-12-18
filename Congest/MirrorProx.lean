import Congest.Comparator
import Congest.LocalSteps

/-!
# The concrete mirror-prox game and regularizer

Finite primal and dual coordinates are stored in a single real vector indexed
by a disjoint sum. This file connects the scalar regularizer calculations to
actual derivatives, Bregman divergences, and the bilinear game.
-/

namespace Congest.MirrorProx

open Finset Real Set
open CongestBroadcast.Optimization

noncomputable section

variable {V J : Type*} [Fintype V] [Fintype J]

abbrev State (J V : Type*) := (J ⊕ V) → ℝ

def primal (w : State J V) (j : J) : ℝ := w (.inl j)
def dual (w : State J V) (v : V) : ℝ := w (.inr v)
def pack (x : J → ℝ) (y : V → ℝ) : State J V := Sum.elim x y

@[simp] theorem primal_pack (x : J → ℝ) (y : V → ℝ) : primal (pack x y) = x := rfl
@[simp] theorem dual_pack (x : J → ℝ) (y : V → ℝ) : dual (pack x y) = y := rfl

/-- Splitting the finite pairing into primal and dual coordinates. -/
theorem dot_split (w u : State J V) :
    dot w u = dot (primal w) (primal u) + dot (dual w) (dual u) := by
  simp [dot, primal, dual, Fintype.sum_sum_type]

def phi (ν : ℝ) (A : V → J → ℝ) (w : State J V) : ℝ :=
  Regularizer.regularizer ν A (primal w) (dual w)

def gradient (ν : ℝ) (A : V → J → ℝ) (w : State J V) : State J V :=
  pack (fun j => 6 * ∑ v, |A v j| * Regularizer.gradX ν (primal w j) (dual w v))
    (fun v => 6 * ∑ j, |A v j| * Regularizer.gradY (primal w j) (dual w v))

/-- The derivative vector paired with an arbitrary direction. -/
theorem gradient_pairing (ν : ℝ) (A : V → J → ℝ) (w d : State J V) :
    dot (gradient ν A w) d =
      6 * ∑ v, ∑ j, |A v j| *
        (Regularizer.gradX ν (primal w j) (dual w v) * primal d j +
         Regularizer.gradY (primal w j) (dual w v) * dual d v) := by
  rw [dot_split]
  unfold gradient
  simp only [primal_pack, dual_pack, dot]
  have hX :
      (∑ j, (6 * ∑ v, |A v j| * Regularizer.gradX ν (primal w j) (dual w v)) * primal d j) =
      6 * ∑ v, ∑ j, |A v j| * Regularizer.gradX ν (primal w j) (dual w v) * primal d j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _hv
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hY :
      (∑ v, (6 * ∑ j, |A v j| * Regularizer.gradY (primal w j) (dual w v)) * dual d v) =
      6 * ∑ v, ∑ j, |A v j| * Regularizer.gradY (primal w j) (dual w v) * dual d v := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _hv
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hX, hY]
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]

/-- The derivative of one incidence, as a continuous linear functional on the
full vector of coordinates. -/
theorem incidence_hasFDerivAt (ν : ℝ) (w : State J V) (j : J) (v : V)
    (hx : 0 < primal w j) :
    HasFDerivAt (fun u : State J V => Regularizer.psi ν (primal u j) (dual u v))
      (Regularizer.gradX ν (primal w j) (dual w v) •
        (ContinuousLinearMap.proj (Sum.inl j) : State J V →L[ℝ] ℝ) +
       Regularizer.gradY (primal w j) (dual w v) •
        (ContinuousLinearMap.proj (Sum.inr v) : State J V →L[ℝ] ℝ)) w := by
  have hdX := (ContinuousLinearMap.proj (.inl j) : State J V →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hdY := (ContinuousLinearMap.proj (.inr v) : State J V →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hlog := (hdX.log (ne_of_gt hx)).sub_const (log ν)
  have hd := ((hdX.mul (hdY.pow 2)).mul_const (1 / 2 : ℝ)).add
    ((hdX.mul hlog).const_mul 16)
  convert hd using 1
  · ext u
    simp only [primal, dual, Regularizer.psi, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Pi.mul_apply]
    ring
  · ext d
    simp [Regularizer.gradX, Regularizer.gradY, primal, dual,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    have hxne : w (Sum.inl j) ≠ 0 := ne_of_gt hx
    field_simp [hxne]
    ring

/-- The actual Fréchet derivative of the full regularizer. -/
theorem phi_hasFDerivAt (ν : ℝ) (A : V → J → ℝ) (w : State J V)
    (hx : ∀ j, 0 < primal w j) :
    HasFDerivAt (phi ν A) (dotCLM (gradient ν A w)) w := by
  have hd := (HasFDerivAt.fun_sum (𝕜 := ℝ) (u := (univ : Finset V)) (fun v _hv =>
    HasFDerivAt.fun_sum (𝕜 := ℝ) (u := (univ : Finset J)) (fun j _hj =>
      (incidence_hasFDerivAt ν w j v (hx j)).const_mul |A v j|))).const_mul 6
  convert hd using 1
  ext d
  rw [dotCLM_apply, gradient_pairing]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    primal, dual]

/-- The matrix divergence is the Bregman divergence of the actual regularizer. -/
theorem bregman_eq_regularizerDivergence
    (ν : ℝ) (A : V → J → ℝ) (w u : State J V) :
    bregman (phi ν A) (gradient ν A) w u =
      Regularizer.regularizerDivergence A (primal w) (dual w) (primal u) (dual u) := by
  unfold bregman
  rw [gradient_pairing]
  unfold phi Regularizer.regularizer Regularizer.regularizerDivergence
  have hscalar : ∀ v j,
      Regularizer.divergence (primal w j) (dual w v) (primal u j) (dual u v) =
        Regularizer.psi ν (primal u j) (dual u v) - Regularizer.psi ν (primal w j) (dual w v) -
        Regularizer.gradX ν (primal w j) (dual w v) * (primal u j - primal w j) -
        Regularizer.gradY (primal w j) (dual w v) * (dual u v - dual w v) := by
    intro v j
    exact (Regularizer.bregman_formula _ _ _ _ _).symm
  simp_rw [hscalar]
  simp only [primal, dual, Pi.sub_apply]
  simp only [mul_sub, mul_add, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The actual feasible product box. -/
def box (ν : ℝ) (U : J → ℝ) : Set (State J V) :=
  {w | (∀ j, ν ≤ primal w j ∧ primal w j ≤ U j) ∧ ∀ v, |dual w v| ≤ 1}

theorem box_convex (ν : ℝ) (U : J → ℝ) : Convex ℝ (box (V := V) ν U) := by
  intro w hw u hu a b ha hb hab
  constructor
  · intro j
    change ν ≤ a * primal w j + b * primal u j ∧
      a * primal w j + b * primal u j ≤ U j
    have hlw := mul_le_mul_of_nonneg_left (hw.1 j).1 ha
    have hlu := mul_le_mul_of_nonneg_left (hu.1 j).1 hb
    have huw := mul_le_mul_of_nonneg_left (hw.1 j).2 ha
    have huu := mul_le_mul_of_nonneg_left (hu.1 j).2 hb
    have hνeq : a * ν + b * ν = ν := by rw [← add_mul, hab, one_mul]
    have hUeq : a * U j + b * U j = U j := by rw [← add_mul, hab, one_mul]
    constructor <;> linarith
  · intro v
    change |a * dual w v + b * dual u v| ≤ 1
    have hwv := abs_le.mp (hw.2 v)
    have huv := abs_le.mp (hu.2 v)
    have hlw := mul_le_mul_of_nonneg_left hwv.1 ha
    have hlu := mul_le_mul_of_nonneg_left huv.1 hb
    have huw := mul_le_mul_of_nonneg_left hwv.2 ha
    have huu := mul_le_mul_of_nonneg_left huv.2 hb
    rw [abs_le]
    constructor <;> nlinarith

theorem primal_pos_of_box {ν : ℝ} (hν : 0 < ν) {U : J → ℝ}
    {w : State J V} (hw : w ∈ box ν U) (j : J) : 0 < primal w j :=
  lt_of_lt_of_le hν (hw.1 j).1

/-- Convexity of the concrete regularizer on the feasible product box. -/
theorem phi_convex {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) (U : J → ℝ) :
    ConvexOn ℝ (box ν U) (phi ν A) := by
  refine ⟨box_convex ν U, ?_⟩
  intro w hw u hu a b ha hb hab
  have hscalar : ∀ v j,
      Regularizer.psi ν (primal (a • w + b • u) j) (dual (a • w + b • u) v) ≤
        a * Regularizer.psi ν (primal w j) (dual w v) +
        b * Regularizer.psi ν (primal u j) (dual u v) := by
    intro v j
    have hw' : (primal w j, dual w v) ∈ Regularizer.scalarDomain :=
      ⟨primal_pos_of_box hν hw j, hw.2 v⟩
    have hu' : (primal u j, dual u v) ∈ Regularizer.scalarDomain :=
      ⟨primal_pos_of_box hν hu j, hu.2 v⟩
    exact (Regularizer.psi_convex ν).2 hw' hu' ha hb hab
  unfold phi Regularizer.regularizer
  calc
    _ ≤ 6 * ∑ v, ∑ j, |A v j| *
        (a * Regularizer.psi ν (primal w j) (dual w v) +
         b * Regularizer.psi ν (primal u j) (dual u v)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro v _hv
      apply Finset.sum_le_sum
      intro j _hj
      exact mul_le_mul_of_nonneg_left (hscalar v j) (abs_nonneg _)
    _ = _ := by
      have ha' : ∀ v j, |A v j| * (a * Regularizer.psi ν (primal w j) (dual w v)) =
          a * (|A v j| * Regularizer.psi ν (primal w j) (dual w v)) := by
        intro v j
        ring
      have hb' : ∀ v j, |A v j| * (b * Regularizer.psi ν (primal u j) (dual u v)) =
          b * (|A v j| * Regularizer.psi ν (primal u j) (dual u v)) := by
        intro v j
        ring
      simp_rw [mul_add, Finset.sum_add_distrib, ha', hb', ← Finset.mul_sum]
      simp only [smul_eq_mul]
      ring

/-- Nonnegativity on the positive-floor domain. -/
theorem phi_nonneg {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) {U : J → ℝ}
    {w : State J V} (hw : w ∈ box ν U) : 0 ≤ phi ν A w := by
  unfold phi Regularizer.regularizer
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro v _hv
  apply Finset.sum_nonneg
  intro j _hj
  apply mul_nonneg (abs_nonneg _)
  have hx := primal_pos_of_box hν hw j
  have hlog : 0 ≤ log (primal w j) - log ν :=
    sub_nonneg.mpr (Real.log_le_log hν (hw.1 j).1)
  unfold Regularizer.psi
  positivity

/-- The initial regularizer value is exactly zero. -/
theorem phi_initial (ν : ℝ) (A : V → J → ℝ) :
    phi ν A (pack (fun _j => ν) (fun _v => 0)) = 0 := by
  simp [phi, Regularizer.regularizer, Regularizer.psi]

/-- Nonnegative Bregman divergences, now for the actual phi and gradient. -/
theorem bregman_nonneg {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) {U : J → ℝ}
    {w u : State J V} (hw : w ∈ box ν U) (hu : u ∈ box ν U) :
    0 ≤ bregman (phi ν A) (gradient ν A) w u := by
  rw [bregman_eq_regularizerDivergence]
  exact Regularizer.regularizerDivergence_nonneg A
    (primal_pos_of_box hν hw) (primal_pos_of_box hν hu) hw.2 hu.2

@[simp] theorem primal_sub (w u : State J V) : primal (w - u) = primal w - primal u := rfl
@[simp] theorem dual_sub (w u : State J V) : dual (w - u) = dual w - dual u := rfl

/-- The actual saddle-point operator of Appendix C.1. -/
def gameGradient (A : V → J → ℝ) (c : J → ℝ) (w : State J V) : State J V :=
  pack (transposeVec A (dual w) + c) (-matVec A (primal w))

theorem gameGradient_pairing (A : V → J → ℝ) (c : J → ℝ) (w d : State J V) :
    dot (gameGradient A c w) d =
      (∑ v, ∑ j, (A v j * dual w v * primal d j - A v j * primal w j * dual d v)) +
        dot c (primal d) := by
  rw [dot_split]
  simp only [gameGradient, primal_pack, dual_pack, dot_add_left, dot_neg_left]
  rw [transpose_pairing]
  have hX : dot (dual w) (matVec A (primal d)) =
      ∑ v, ∑ j, A v j * dual w v * primal d j := by
    unfold dot matVec
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hY : dot (matVec A (primal w)) (dual d) =
      ∑ v, ∑ j, A v j * primal w j * dual d v := by
    unfold dot matVec
    simp_rw [Finset.sum_mul]
  rw [hX, hY]
  simp_rw [Finset.sum_sub_distrib]
  ring

/-- Exact finite-sum identity behind the concrete C.10 inequality. -/
theorem gameGradient_difference_pairing
    (A : V → J → ℝ) (c : J → ℝ) (w w' d : State J V) :
    dot (gameGradient A c w' - gameGradient A c w) d =
      ∑ v, ∑ j, A v j *
        ((dual w' v - dual w v) * primal d j - (primal w' j - primal w j) * dual d v) := by
  rw [dot_sub_left, gameGradient_pairing, gameGradient_pairing]
  simp only [mul_sub, sub_mul, ← mul_assoc, Finset.sum_sub_distrib]
  ring

/-- Relative Lipschitzness for the true game operator and true Bregman
expression, combining the scalar proof with the derivative identification. -/
theorem game_relative_lipschitz
    {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) (c U : J → ℝ)
    {w w' w'' : State J V}
    (hw : w ∈ box ν U) (hw' : w' ∈ box ν U) (hw'' : w'' ∈ box ν U) :
    dot (gameGradient A c w' - gameGradient A c w) (w' - w'') ≤
      bregman (phi ν A) (gradient ν A) w w' +
      bregman (phi ν A) (gradient ν A) w' w'' := by
  rw [gameGradient_difference_pairing, bregman_eq_regularizerDivergence,
    bregman_eq_regularizerDivergence]
  simpa only [primal_sub, dual_sub, Pi.sub_apply] using
    Regularizer.matrix_relative_lipschitz A
      (primal_pos_of_box hν hw) (primal_pos_of_box hν hw') (primal_pos_of_box hν hw'')
      hw.2 hw'.2 hw''.2

/-- The saddle-point operator's pairing is exactly the primal-dual gap. -/
theorem gameGradient_gap (A : V → J → ℝ) (c : J → ℝ) (w u : State J V) :
    dot (gameGradient A c w) (w - u) =
      game A c (primal w) (dual u) - game A c (primal u) (dual w) := by
  rw [dot_split]
  simp only [gameGradient, primal_pack, dual_pack, primal_sub, dual_sub]
  exact game_gradient_identity A c (primal w) (primal u) (dual w) (dual u)

/-- Averaging keeps every coordinate in its closed interval. -/
theorem mean_coordinate_mem (N : ℕ) (hN : 0 < N) (x : ℕ → ℝ) (a b : ℝ)
    (hx : ∀ t < N, a ≤ x t ∧ x t ≤ b) :
    a ≤ (∑ t ∈ range N, x t) / N ∧ (∑ t ∈ range N, x t) / N ≤ b := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (N : ℝ) * a ≤ ∑ t ∈ range N, x t := by
    calc
      _ = ∑ _t ∈ range N, a := by simp
      _ ≤ _ := Finset.sum_le_sum (fun t ht => (hx t (Finset.mem_range.mp ht)).1)
  have hhi : (∑ t ∈ range N, x t) ≤ (N : ℝ) * b := by
    calc
      _ ≤ ∑ _t ∈ range N, b :=
        Finset.sum_le_sum (fun t ht => (hx t (Finset.mem_range.mp ht)).2)
      _ = _ := by simp
  constructor
  · apply (le_div_iff₀ hNpos).2
    simpa only [mul_comm] using hlo
  · apply (div_le_iff₀ hNpos).2
    simpa only [mul_comm] using hhi

@[simp] theorem primal_mean (N : ℕ) (w : ℕ → State J V) :
    primal (mean N w) = mean N (fun t => primal (w t)) := rfl
@[simp] theorem dual_mean (N : ℕ) (w : ℕ → State J V) :
    dual (mean N w) = mean N (fun t => dual (w t)) := rfl

theorem mean_box {ν : ℝ} {U : J → ℝ} (N : ℕ) (hN : 0 < N)
    (w : ℕ → State J V) (hw : ∀ t < N, w t ∈ box ν U) :
    mean N w ∈ box ν U := by
  constructor
  · intro j
    exact mean_coordinate_mem N hN (fun t => primal (w t) j) ν (U j)
      (fun t ht => (hw t ht).1 j)
  · intro v
    exact abs_le.mpr (mean_coordinate_mem N hN (fun t => dual (w t) v) (-1) 1
      (fun t ht => abs_le.mp ((hw t ht).2 v)))

def epsX (n : ℝ) : ℝ := 1 / (512 * n ^ 3)
def epsY (n : ℝ) : ℝ := 1 / (4096 * n)

/-- Coordinatewise perturbation bounds from Definition C.1. -/
def AccurateError (n : ℝ) (e : State J V) : Prop :=
  (∀ j, |primal e j| ≤ epsX n) ∧ ∀ v, |dual e v| ≤ epsY n

/-- The exact finite-dimensional error estimate used in C.5. -/
theorem error_pairing_bound
    {ν n : ℝ} (hν : 0 < ν) (hn : 0 < n) {U : J → ℝ}
    {w u e : State J V} (hw : w ∈ box ν U) (hu : u ∈ box ν U)
    (he : AccurateError n e) :
    |dot e (w - u)| ≤ epsX n * (∑ j, U j) + 2 * epsY n * (Fintype.card V : ℝ) := by
  have hx : |dot (primal e) (primal w - primal u)| ≤ epsX n * ∑ j, U j := by
    apply abs_dot_le _ _ _ _ (by unfold epsX; positivity) he.1
    intro j
    exact box_coordinate_distance _ _ _
      ⟨le_of_lt (primal_pos_of_box hν hw j), (hw.1 j).2⟩
      ⟨le_of_lt (primal_pos_of_box hν hu j), (hu.1 j).2⟩
  have hy : |dot (dual e) (dual w - dual u)| ≤ epsY n * ∑ _v : V, (2 : ℝ) := by
    apply abs_dot_le _ _ _ _ (by unfold epsY; positivity) he.2
    intro v
    exact potential_coordinate_distance _ _ (abs_le.mp (hw.2 v)) (abs_le.mp (hu.2 v))
  rw [dot_split, primal_sub, dual_sub]
  calc
    _ ≤ |dot (primal e) (primal w - primal u)| + |dot (dual e) (dual w - dual u)| :=
      abs_add_le _ _
    _ ≤ epsX n * (∑ j, U j) + epsY n * ∑ _v : V, (2 : ℝ) := add_le_add hx hy
    _ = _ := by simp; ring

/-- The two perturbations in one mirror-prox iteration contribute at most .02. -/
theorem two_errors_bound
    {ν n : ℝ} (hν : 0 < ν) (hn : 0 < n) {U : J → ℝ}
    (hU : (∑ j, U j) ≤ 4 * n ^ 3) (hV : (Fintype.card V : ℝ) ≤ n)
    {u w z e e' : State J V}
    (hu : u ∈ box ν U) (hw : w ∈ box ν U) (hz : z ∈ box ν U)
    (he : AccurateError n e) (he' : AccurateError n e') :
    dot e' (u - w) + dot e (w - z) ≤ (1 : ℝ) / 50 := by
  have h1 := error_pairing_bound hν hn hu hw he'
  have h2 := error_pairing_bound hν hn hw hz he
  have hxpos : 0 ≤ epsX n := by unfold epsX; positivity
  have hypos : 0 ≤ epsY n := by unfold epsY; positivity
  have hU' := mul_le_mul_of_nonneg_left hU hxpos
  have hV' := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2 * epsY n by positivity)
  have hbudget := accurate_step_error_constant n hn
  change 8 * n ^ 3 * epsX n + 4 * n * epsY n ≤ (1 : ℝ) / 50 at hbudget
  linarith [le_abs_self (dot e' (u - w)), le_abs_self (dot e (w - z))]

/-- Theorem C.5 for the actual regularizer and actual game, conditional only on
feasible iterates being the stated accurate proximal minimizers. All convexity,
differentiability, relative Lipschitzness, perturbation summation, and averaging
requirements are proved above, rather than supplied as hypotheses. -/
theorem mirror_prox_game_gap
    {ν n : ℝ} (hν : 0 < ν) (hn : 0 < n)
    (A : V → J → ℝ) (c U : J → ℝ)
    (hU : (∑ j, U j) ≤ 4 * n ^ 3) (hV : (Fintype.card V : ℝ) ≤ n)
    (N : ℕ) (hN : 0 < N) (w z e e' : ℕ → State J V)
    (hw : ∀ t ≤ N, w t ∈ box ν U) (hz : ∀ t < N, z t ∈ box ν U)
    (hstart : w 0 = pack (fun _j => ν) (fun _v => 0))
    (he : ∀ t < N, AccurateError n (e t)) (he' : ∀ t < N, AccurateError n (e' t))
    (hfirst : ∀ t < N, IsMinOn
      (fun v => dot (gameGradient A c (w t) + e t) v + bregman (phi ν A) (gradient ν A) (w t) v)
      (box ν U) (z t))
    (hsecond : ∀ t < N, IsMinOn
      (fun v => dot (gameGradient A c (z t) + e' t) v + bregman (phi ν A) (gradient ν A) (w t) v)
      (box ν U) (w (t + 1)))
    (u : State J V) (hu : u ∈ box ν U) :
    game A c (primal (mean N z)) (dual u) - game A c (primal u) (dual (mean N z)) ≤
      phi ν A u / N + 1 / 50 := by
  have hregret := mirror_prox_regret_of_minimizers (phi ν A) (gradient ν A)
    (box ν U) (box_convex ν U) (gameGradient A c) N w z e e' u hu hw hz
    (fun v hv => phi_hasFDerivAt ν A v (primal_pos_of_box hν hv)) hfirst hsecond
    (fun t ht => game_relative_lipschitz hν A c U (hw t (Nat.le_of_lt ht))
      (hz t ht) (hw (t + 1) (Nat.succ_le_of_lt ht)))
    (bregman_nonneg hν A (hw N le_rfl) hu)
  have hinit : bregman (phi ν A) (gradient ν A) (w 0) u ≤ phi ν A u := by
    apply initial_bregman_bound_of_minimum (phi ν A) (gradient ν A) (box ν U)
      (box_convex ν U) (w 0) u (hw 0 (Nat.zero_le N)) hu
    · rw [hstart, phi_initial]
    · exact fun v hv => phi_nonneg hν A hv
    · exact phi_hasFDerivAt ν A (w 0) (primal_pos_of_box hν (hw 0 (Nat.zero_le N)))
  have herror : ∀ t < N,
      dot (e' t) (u - w (t + 1)) + dot (e t) (w (t + 1) - z t) ≤ (1 : ℝ) / 50 := by
    intro t ht
    exact two_errors_bound hν hn hU hV hu (hw (t + 1) (Nat.succ_le_of_lt ht))
      (hz t ht) (he t ht) (he' t ht)
  simp_rw [gameGradient_gap] at hregret
  rw [primal_mean, dual_mean]
  exact average_game_gap_of_regret A c (primal u) (dual u) N hN
    (fun t => primal (z t)) (fun t => dual (z t)) _ _ (phi ν A u) (1 / 50)
    hregret hinit herror

/-- The primal coordinate of the actual gradient matches the block formula. -/
theorem gradient_primal_eq_xGradient
    (ν : ℝ) (A : V → J → ℝ) (x : J → ℝ) (y : V → ℝ) (j : J) :
    primal (gradient ν A (pack x y)) j =
      LocalSteps.xGradient ν (fun v => |A v j|) y (x j) := by
  simp only [gradient, primal_pack, dual_pack, LocalSteps.xGradient, Regularizer.gradX]
  have hterm : ∀ v, 6 * (|A v j| * ((y v) ^ 2 / 2 + 16 * (log (x j) - log ν + 1))) =
      3 * (|A v j| * (y v) ^ 2) + 96 * |A v j| * (log (x j) - log ν + 1) := by
    intro v
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The dual coordinate of the actual gradient matches the block formula. -/
theorem gradient_dual_eq
    (ν : ℝ) (A : V → J → ℝ) (x : J → ℝ) (y : V → ℝ) (v : V) :
    dual (gradient ν A (pack x y)) v = 6 * (∑ j, |A v j| * x j) * y v := by
  simp only [gradient, primal_pack, dual_pack, Regularizer.gradY]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  ring

/-- Bregman support plus the first-order condition proves global signal
maximization on the box. -/
theorem signal_max_of_stationarity
    {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) (U : J → ℝ)
    (s p : State J V) (hp : p ∈ box ν U)
    (hstationarity : ∀ u ∈ box ν U, dot (s - gradient ν A p) (u - p) ≤ 0) :
    IsMaxOn (fun u => dot s u - phi ν A u) (box ν U) p := by
  intro u hu
  change dot s u - phi ν A u ≤ dot s p - phi ν A p
  have hs := hstationarity u hu
  have hb := bregman_nonneg hν A hp hu
  unfold bregman at hb
  simp only [dot_sub_left, dot_sub_right] at hs hb
  linarith

/-- Lemma C.12(c): simultaneous exact block responses globally maximize the
true signal objective. The positivity assumptions state that every row and
column has at least one incidence. -/
theorem fixed_block_maximizer
    {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) (U sx : J → ℝ) (sy : V → ℝ)
    (hU : ∀ j, ν ≤ U j)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (x : J → ℝ) (y : V → ℝ)
    (hx : x = LocalSteps.blockX ν U sx A y)
    (hy : y = LocalSteps.blockY sy A x) :
    IsMaxOn (fun u => dot (pack sx sy) u - phi ν A u) (box ν U) (pack x y) := by
  have hxbox : ∀ j, ν ≤ x j ∧ x j ≤ U j := by
    intro j
    rw [hx]
    exact LocalSteps.X_mem hν (hU j)
  have hybox : ∀ v, |y v| ≤ 1 := by
    intro v
    rw [hy]
    exact LocalSteps.blockY_mem sy A x v
  have hp : pack x y ∈ box ν U := ⟨hxbox, hybox⟩
  apply signal_max_of_stationarity hν A U (pack sx sy) (pack x y) hp
  intro u hu
  rw [dot_split]
  simp only [primal_sub, dual_sub, primal_pack, dual_pack, dot, Pi.sub_apply]
  apply add_nonpos
  · apply Finset.sum_nonpos
    intro j _hj
    rw [gradient_primal_eq_xGradient]
    have hs := LocalSteps.X_stationarity (s := sx j) (w := fun v => |A v j|)
      (y := y) hν (hU j) (hcol j) (hu.1 j)
    have heq : LocalSteps.X ν (U j) (sx j) (fun v => |A v j|) y = x j :=
      (congrFun hx j).symm
    rw [heq] at hs
    exact hs
  · apply Finset.sum_nonpos
    intro v _hv
    rw [gradient_dual_eq]
    have hσ := LocalSteps.weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v)
      (fun j => hν.trans_le (hxbox j).1)
    have hs := LocalSteps.Y_stationarity (s := sy v) hσ (abs_le.mp (hu.2 v))
    have heq : LocalSteps.clip (-1) 1 (sy v / (6 * ∑ j, |A v j| * x j)) = y v :=
      (congrFun hy v).symm
    rw [heq] at hs
    exact hs

/-- Maximizing the signal objective is exactly minimizing the proximal
objective with the corresponding game vector. -/
theorem prox_min_of_signal_max
    (ν : ℝ) (A : V → J → ℝ) (U : J → ℝ) (w p ξ : State J V)
    (hmax : IsMaxOn (fun u => dot (gradient ν A w - ξ) u - phi ν A u) (box ν U) p) :
    IsMinOn (fun u => dot ξ u + bregman (phi ν A) (gradient ν A) w u) (box ν U) p := by
  intro u hu
  change dot ξ p + bregman (phi ν A) (gradient ν A) w p ≤
    dot ξ u + bregman (phi ν A) (gradient ν A) w u
  have h := hmax hu
  change dot (gradient ν A w - ξ) u - phi ν A u ≤
    dot (gradient ν A w - ξ) p - phi ν A p at h
  unfold bregman
  simp only [dot_sub_left, dot_sub_right] at *
  linarith

/-- A convenient form of C.12 for a signal specified by its primal and dual
coordinates. This is the bridge used after the corrected signals in C.14. -/
theorem fixed_block_prox_minimizer
    {ν : ℝ} (hν : 0 < ν) (A : V → J → ℝ) (U sx : J → ℝ) (sy : V → ℝ)
    (hU : ∀ j, ν ≤ U j)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (w p ξ : State J V)
    (hsignal : pack sx sy = gradient ν A w - ξ)
    (hx : primal p = LocalSteps.blockX ν U sx A (dual p))
    (hy : dual p = LocalSteps.blockY sy A (primal p)) :
    IsMinOn (fun u => dot ξ u + bregman (phi ν A) (gradient ν A) w u) (box ν U) p := by
  apply prox_min_of_signal_max ν A U w p ξ
  have hm := fixed_block_maximizer hν A U sx sy hU hcol hrow (primal p) (dual p) hx hy
  have hpack : pack (primal p) (dual p) = p := by
    funext i
    cases i <;> rfl
  rw [hpack, hsignal] at hm
  exact hm

end
end Congest.MirrorProx
