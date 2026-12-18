import Mathlib

/-!
# Optimization lemmas for Optimal Congest Broadcast

This file formalizes algebraic parts of Appendix C and the numerical budget in
Lemma A.2 of the supplied paper.  It introduces no axioms and has no `sorry`.
The abstract mirror-prox theorems take their optimality and relative-Lipschitz
conditions as explicit hypotheses.  They do not assert that the paper's
regularizer or distributed procedure satisfies those conditions.
-/

namespace CongestBroadcast.Optimization

open Finset

noncomputable section

/-- The finite-dimensional real pairing used throughout this file. -/
def dot {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * y i

section Dot

variable {ι : Type*} [Fintype ι]

@[simp] theorem dot_add_left (a b c : ι → ℝ) :
    dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

@[simp] theorem dot_sub_left (a b c : ι → ℝ) :
    dot (a - b) c = dot a c - dot b c := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

@[simp] theorem dot_add_right (a b c : ι → ℝ) :
    dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

@[simp] theorem dot_sub_right (a b c : ι → ℝ) :
    dot a (b - c) = dot a b - dot a c := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem dot_neg_left (a b : ι → ℝ) : dot (-a) b = -dot a b := by
  simp [dot, Finset.sum_neg_distrib]

@[simp] theorem dot_neg_right (a b : ι → ℝ) : dot a (-b) = -dot a b := by
  simp [dot, Finset.sum_neg_distrib]

theorem dot_comm (a b : ι → ℝ) : dot a b = dot b a := by
  simp [dot, mul_comm]

/-- The finite pairing, bundled as a continuous linear functional. -/
def dotCLM (a : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

@[simp] theorem dotCLM_apply (a x : ι → ℝ) : dotCLM a x = dot a x := by
  simp [dotCLM, dot]

theorem hasFDerivAt_dot (a z : ι → ℝ) :
    HasFDerivAt (dot a) (dotCLM a) z := by
  convert (dotCLM a).hasFDerivAt (x := z) using 1
  ext x
  exact (dotCLM_apply a x).symm

end Dot

section MirrorProx

variable {ι : Type*} [Fintype ι]

/-- Bregman expression, with the gradient supplied explicitly. -/
def bregman (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (w u : ι → ℝ) : ℝ :=
  φ u - φ w - dot (grad w) (u - w)

/-- Algebraic identity behind Lemma C.3. -/
theorem bregman_three_point_identity
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (w z u : ι → ℝ) :
    bregman φ grad w u - bregman φ grad z u - bregman φ grad w z =
      dot (grad z - grad w) (u - z) := by
  simp only [bregman, dot_sub_left, dot_sub_right]
  ring

/-- Lemma C.3 from the precise first-order optimality condition. -/
theorem three_point_of_first_order
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (w z u ξ : ι → ℝ)
    (hfirst : 0 ≤ dot (ξ + grad z - grad w) (u - z)) :
    dot ξ (z - u) ≤
      bregman φ grad w u - bregman φ grad z u - bregman φ grad w z := by
  rw [bregman_three_point_identity]
  simp only [dot_sub_left, dot_add_left, dot_sub_right] at *
  linarith

/-- Differentiating the actual proximal objective gives the vector appearing
in the first-order condition of C.3. -/
theorem prox_objective_hasFDerivAt
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (w z ξ : ι → ℝ)
    (hgrad : HasFDerivAt φ (dotCLM (grad z)) z) :
    HasFDerivAt (fun u => dot ξ u + bregman φ grad w u)
      (dotCLM (ξ + grad z - grad w)) z := by
  have hshift := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const w
  have hcomp := (hasFDerivAt_dot (grad w) (z - w)).comp z hshift
  have hd := (hasFDerivAt_dot ξ z).add ((hgrad.sub_const (φ w)).sub hcomp)
  convert hd using 1
  ext v
  simp [dotCLM_apply, dot_add_left, dot_sub_left]
  ring

/-- Lemma C.3 for an actual minimizer over a convex set. No first-order
optimality condition is assumed: it follows from the derivative and the
minimum using mathlib's constrained Fermat theorem. -/
theorem three_point_of_minimizer
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (W : Set (ι → ℝ)) (hW : Convex ℝ W)
    (w z u ξ : ι → ℝ) (hz : z ∈ W) (hu : u ∈ W)
    (hgrad : HasFDerivAt φ (dotCLM (grad z)) z)
    (hmin : IsMinOn (fun v => dot ξ v + bregman φ grad w v) W z) :
    dot ξ (z - u) ≤
      bregman φ grad w u - bregman φ grad z u - bregman φ grad w z := by
  apply three_point_of_first_order φ grad w z u ξ
  have hd := prox_objective_hasFDerivAt φ grad w z ξ hgrad
  have htan := sub_mem_posTangentConeAt_of_segment_subset (hW.segment_subset hz hu)
  have hfirst := hmin.localize.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt htan
  simpa only [dotCLM_apply] using hfirst

/-- The one-iteration estimate used in the proof of Lemma C.4.

`hsecond` and `hfirst` are the two three-point inequalities, including the
perturbations; `hrelative` is relative Lipschitzness at these three points.
-/
theorem mirror_prox_one_step
    (B : (ι → ℝ) → (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → (ι → ℝ))
    (w z v u e e' : ι → ℝ)
    (hsecond : dot (g z + e') (v - u) ≤ B w u - B v u - B w v)
    (hfirst : dot (g w + e) (z - v) ≤ B w v - B z v - B w z)
    (hrelative : dot (g z - g w) (z - v) ≤ B w z + B z v) :
    dot (g z) (z - u) ≤
      B w u - B v u + dot e' (u - v) + dot e (v - z) := by
  simp only [dot_add_left, dot_sub_left, dot_sub_right] at *
  linarith

/-- Finite telescoping, used to retain the exact terminal Bregman term. -/
theorem sum_successive_sub (d : ℕ → ℝ) (N : ℕ) :
    (∑ t ∈ range N, (d t - d (t + 1))) = d 0 - d N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    ring

/-- A scalar telescoping bound; its hypotheses are pointwise inequalities. -/
theorem telescope_regret
    (N : ℕ) (regret error potential : ℕ → ℝ)
    (hstep : ∀ t < N,
      regret t ≤ potential t - potential (t + 1) + error t)
    (hterminal : 0 ≤ potential N) :
    (∑ t ∈ range N, regret t) ≤
      potential 0 + ∑ t ∈ range N, error t := by
  have hsum : (∑ t ∈ range N, regret t) ≤
      ∑ t ∈ range N, (potential t - potential (t + 1) + error t) := by
    apply Finset.sum_le_sum
    intro t ht
    exact hstep t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib, sum_successive_sub] at hsum
  linarith

/-- Lemma C.4, expressed with the exact hypotheses actually used in its proof. -/
theorem mirror_prox_regret
    (B : (ι → ℝ) → (ι → ℝ) → ℝ)
    (g : (ι → ℝ) → (ι → ℝ))
    (N : ℕ) (w z e e' : ℕ → (ι → ℝ)) (u : ι → ℝ)
    (hsecond : ∀ t < N,
      dot (g (z t) + e' t) (w (t + 1) - u) ≤
        B (w t) u - B (w (t + 1)) u - B (w t) (w (t + 1)))
    (hfirst : ∀ t < N,
      dot (g (w t) + e t) (z t - w (t + 1)) ≤
        B (w t) (w (t + 1)) - B (z t) (w (t + 1)) - B (w t) (z t))
    (hrelative : ∀ t < N,
      dot (g (z t) - g (w t)) (z t - w (t + 1)) ≤
        B (w t) (z t) + B (z t) (w (t + 1)))
    (hterminal : 0 ≤ B (w N) u) :
    (∑ t ∈ range N, dot (g (z t)) (z t - u)) ≤
      B (w 0) u + ∑ t ∈ range N,
        (dot (e' t) (u - w (t + 1)) + dot (e t) (w (t + 1) - z t)) := by
  apply telescope_regret N
    (fun t => dot (g (z t)) (z t - u))
    (fun t => dot (e' t) (u - w (t + 1)) + dot (e t) (w (t + 1) - z t))
    (fun t => B (w t) u)
  · intro t ht
    have h := mirror_prox_one_step B g (w t) (z t) (w (t + 1)) u
      (e t) (e' t) (hsecond t ht) (hfirst t ht) (hrelative t ht)
    linarith
  · exact hterminal

/-- The regret bound for actual perturbed proximal minimizers, rather than
points for which the proximal inequalities are assumed. -/
theorem mirror_prox_regret_of_minimizers
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (W : Set (ι → ℝ)) (hW : Convex ℝ W)
    (g : (ι → ℝ) → (ι → ℝ))
    (N : ℕ) (w z e e' : ℕ → (ι → ℝ)) (u : ι → ℝ) (hu : u ∈ W)
    (hw : ∀ t ≤ N, w t ∈ W) (hz : ∀ t < N, z t ∈ W)
    (hgrad : ∀ v ∈ W, HasFDerivAt φ (dotCLM (grad v)) v)
    (hfirst : ∀ t < N, IsMinOn
      (fun v => dot (g (w t) + e t) v + bregman φ grad (w t) v) W (z t))
    (hsecond : ∀ t < N, IsMinOn
      (fun v => dot (g (z t) + e' t) v + bregman φ grad (w t) v) W (w (t + 1)))
    (hrelative : ∀ t < N,
      dot (g (z t) - g (w t)) (z t - w (t + 1)) ≤
        bregman φ grad (w t) (z t) + bregman φ grad (z t) (w (t + 1)))
    (hterminal : 0 ≤ bregman φ grad (w N) u) :
    (∑ t ∈ range N, dot (g (z t)) (z t - u)) ≤
      bregman φ grad (w 0) u + ∑ t ∈ range N,
        (dot (e' t) (u - w (t + 1)) + dot (e t) (w (t + 1) - z t)) := by
  apply mirror_prox_regret (bregman φ grad) g N w z e e' u
  · intro t ht
    exact three_point_of_minimizer φ grad W hW (w t) (w (t + 1)) u
      (g (z t) + e' t) (hw (t + 1) (Nat.succ_le_of_lt ht)) hu
      (hgrad _ (hw (t + 1) (Nat.succ_le_of_lt ht))) (hsecond t ht)
  · intro t ht
    exact three_point_of_minimizer φ grad W hW (w t) (z t) (w (t + 1))
      (g (w t) + e t) (hz t ht) (hw (t + 1) (Nat.succ_le_of_lt ht))
      (hgrad _ (hz t ht)) (hfirst t ht)
  · exact hrelative
  · exact hterminal

/-- The averaging and uniform-error step of Theorem C.5. -/
theorem average_regret_bound
    (N : ℕ) (hN : 0 < N) (regret error : ℕ → ℝ) (initial cost ε : ℝ)
    (hregret : (∑ t ∈ range N, regret t) ≤ initial + ∑ t ∈ range N, error t)
    (hcost : initial ≤ cost)
    (herror : ∀ t < N, error t ≤ ε) :
    (∑ t ∈ range N, regret t) / N ≤ cost / N + ε := by
  have hsum : (∑ t ∈ range N, error t) ≤ (N : ℝ) * ε := by
    calc
      (∑ t ∈ range N, error t) ≤ ∑ _t ∈ range N, ε := by
        apply Finset.sum_le_sum
        intro t ht
        exact herror t (Finset.mem_range.mp ht)
      _ = (N : ℝ) * ε := by simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ hNpos).2
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  rw [add_mul, div_mul_cancel₀ _ hNne]
  linarith

/-- The initial Bregman cost is bounded by the comparator cost when the
initial point has regularizer value zero and satisfies its first-order minimum
condition. -/
theorem initial_bregman_bound
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (w u : ι → ℝ) (hzero : φ w = 0)
    (hminimum : 0 ≤ dot (grad w) (u - w)) :
    bregman φ grad w u ≤ φ u := by
  simp only [bregman, hzero]
  linarith

/-- The initial Bregman bound from an actual minimum of φ on a convex set. -/
theorem initial_bregman_bound_of_minimum
    (φ : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → (ι → ℝ))
    (W : Set (ι → ℝ)) (hW : Convex ℝ W)
    (w u : ι → ℝ) (hw : w ∈ W) (hu : u ∈ W) (hzero : φ w = 0)
    (hnonneg : ∀ v ∈ W, 0 ≤ φ v)
    (hgrad : HasFDerivAt φ (dotCLM (grad w)) w) :
    bregman φ grad w u ≤ φ u := by
  apply initial_bregman_bound φ grad w u hzero
  have hmin : IsMinOn φ W w := by
    intro v hv
    simpa only [hzero] using hnonneg v hv
  have htan := sub_mem_posTangentConeAt_of_segment_subset (hW.segment_subset hw hu)
  simpa only [dotCLM_apply] using
    hmin.localize.hasFDerivWithinAt_nonneg hgrad.hasFDerivWithinAt htan

end MirrorProx

section BilinearGame

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Matrix-vector product, written as a finite sum. -/
def matVec (A : ι → κ → ℝ) (x : κ → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * x j

/-- Transposed matrix-vector product. -/
def transposeVec (A : ι → κ → ℝ) (y : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, A i j * y i

/-- The affine-bilinear game of Appendix C.1. -/
def game (A : ι → κ → ℝ) (c x : κ → ℝ) (y : ι → ℝ) : ℝ :=
  dot y (matVec A x) + dot c x

/-- Adjoint identity for the explicit finite matrix. -/
theorem transpose_pairing (A : ι → κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    dot (transposeVec A y) x = dot y (matVec A x) := by
  unfold dot transposeVec matVec
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- The exact cancellation converting a game-gradient pairing into a gap. -/
theorem game_gradient_identity
    (A : ι → κ → ℝ) (c x x' : κ → ℝ) (y y' : ι → ℝ) :
    dot (transposeVec A y + c) (x - x') +
      dot (-matVec A x) (y - y') =
      game A c x y' - game A c x' y := by
  simp only [dot_add_left, dot_sub_right, dot_neg_left, game]
  rw [transpose_pairing, transpose_pairing]
  rw [dot_comm (matVec A x) y, dot_comm (matVec A x) y']
  ring

/-- The coordinatewise average of a finite sequence of vectors. -/
def mean {α : Type*} (N : ℕ) (x : ℕ → α → ℝ) (i : α) : ℝ :=
  (∑ t ∈ range N, x t i) / N

/-- Pairing commutes with finite averages in the left argument. -/
theorem dot_mean_left (N : ℕ) (x : ℕ → κ → ℝ) (y : κ → ℝ) :
    dot (mean N x) y = (∑ t ∈ range N, dot (x t) y) / N := by
  unfold dot mean
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- Pairing commutes with finite averages in the right argument. -/
theorem dot_mean_right (N : ℕ) (x : κ → ℝ) (y : ℕ → κ → ℝ) :
    dot x (mean N y) = (∑ t ∈ range N, dot x (y t)) / N := by
  rw [dot_comm, dot_mean_left]
  congr 1
  apply Finset.sum_congr rfl
  intro t _ht
  exact dot_comm (y t) x

/-- Applying a matrix commutes with finite averaging. -/
theorem matVec_mean (A : ι → κ → ℝ) (N : ℕ) (x : ℕ → κ → ℝ) :
    matVec A (mean N x) = mean N (fun t => matVec A (x t)) := by
  funext i
  unfold matVec mean
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- The game is linear in the primal argument, including its cost term. -/
theorem game_mean_left (A : ι → κ → ℝ) (c : κ → ℝ)
    (N : ℕ) (x : ℕ → κ → ℝ) (y : ι → ℝ) :
    game A c (mean N x) y = (∑ t ∈ range N, game A c (x t) y) / N := by
  unfold game
  rw [matVec_mean, dot_mean_right, dot_mean_right, ← add_div,
    Finset.sum_add_distrib]

/-- The game is affine in its dual argument. The nonempty-average hypothesis
is essential here because the primal cost term is constant in that argument. -/
theorem game_mean_right (A : ι → κ → ℝ) (c x : κ → ℝ)
    (N : ℕ) (hN : 0 < N) (y : ℕ → ι → ℝ) :
    game A c x (mean N y) = (∑ t ∈ range N, game A c x (y t)) / N := by
  unfold game
  rw [dot_mean_left, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp

/-- The averaged gradient gaps are exactly the gap of the averaged iterates. -/
theorem game_gap_mean (A : ι → κ → ℝ) (c x' : κ → ℝ) (y' : ι → ℝ)
    (N : ℕ) (hN : 0 < N) (x : ℕ → κ → ℝ) (y : ℕ → ι → ℝ) :
    game A c (mean N x) y' - game A c x' (mean N y) =
      (∑ t ∈ range N, (game A c (x t) y' - game A c x' (y t))) / N := by
  rw [game_mean_left, game_mean_right A c x' N hN, ← sub_div,
    Finset.sum_sub_distrib]

/-- The precise averaging conclusion used in Theorem C.5. -/
theorem average_game_gap_of_regret
    (A : ι → κ → ℝ) (c x' : κ → ℝ) (y' : ι → ℝ)
    (N : ℕ) (hN : 0 < N) (x : ℕ → κ → ℝ) (y : ℕ → ι → ℝ)
    (error : ℕ → ℝ) (initial cost ε : ℝ)
    (hregret :
      (∑ t ∈ range N, (game A c (x t) y' - game A c x' (y t))) ≤
        initial + ∑ t ∈ range N, error t)
    (hcost : initial ≤ cost)
    (herror : ∀ t < N, error t ≤ ε) :
    game A c (mean N x) y' - game A c x' (mean N y) ≤ cost / N + ε := by
  rw [game_gap_mean A c x' y' N hN]
  exact average_regret_bound N hN _ error initial cost ε hregret hcost herror

end BilinearGame

section CoordinateErrors

variable {ι : Type*} [Fintype ι]

/-- Coordinate bounds imply a finite pairing bound. -/
theorem abs_dot_le
    (e d U : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (he : ∀ i, |e i| ≤ ε) (hd : ∀ i, |d i| ≤ U i) :
    |dot e d| ≤ ε * ∑ i, U i := by
  calc
    |dot e d| ≤ ∑ i, |e i * d i| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * U i := by
      apply Finset.sum_le_sum
      intro i _hi
      rw [abs_mul]
      exact mul_le_mul (he i) (hd i) (abs_nonneg _) hε
    _ = ε * ∑ i, U i := by rw [Finset.mul_sum]

/-- Distances between two coordinates in [0,U] are bounded by U. -/
theorem box_coordinate_distance (a b U : ℝ)
    (ha : 0 ≤ a ∧ a ≤ U) (hb : 0 ≤ b ∧ b ≤ U) :
    |a - b| ≤ U := by
  rw [abs_le]
  constructor <;> linarith

/-- Potentials in [-1,1] have pairwise distance at most two. -/
theorem potential_coordinate_distance (a b : ℝ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    |a - b| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith

/-- The explicit error budget in Theorem C.5. -/
theorem accurate_step_error_constant (n : ℝ) (hn : 0 < n) :
    8 * n ^ 3 * (1 / (512 * n ^ 3)) +
      4 * n * (1 / (4096 * n)) ≤ (1 : ℝ) / 50 := by
  have hnne : n ≠ 0 := ne_of_gt hn
  field_simp
  nlinarith [sq_pos_of_pos hn]

end CoordinateErrors

section ConcreteObjective

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The sum of coordinate absolute values. -/
def oneNorm {α : Type*} [Fintype α] (x : α → ℝ) : ℝ := ∑ i, |x i|

/-- The pseudoflow objective in its incidence-matrix form. -/
def objective (A : ι → κ → ℝ) (c x : κ → ℝ) : ℝ :=
  oneNorm (matVec A x) + dot c x

/-- A maximizing potential, with the paper's convention sign(0)=0. -/
def signPotential (z : ℝ) : ℝ := if z = 0 then 0 else if 0 < z then 1 else -1

theorem signPotential_mem (z : ℝ) : -1 ≤ signPotential z ∧ signPotential z ≤ 1 := by
  unfold signPotential
  split_ifs <;> norm_num

theorem signPotential_mul (z : ℝ) : signPotential z * z = |z| := by
  by_cases hz : z = 0
  · simp [signPotential, hz]
  · by_cases hpos : 0 < z
    · simp [signPotential, hz, hpos, abs_of_pos hpos]
    · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hz
      simp [signPotential, hz, hpos, abs_of_neg hneg]

/-- Every feasible potential provides a lower bound on F. -/
theorem game_le_objective
    (A : ι → κ → ℝ) (c x : κ → ℝ) (y : ι → ℝ)
    (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) :
    game A c x y ≤ objective A c x := by
  unfold game objective
  apply add_le_add_right
  unfold dot oneNorm
  apply Finset.sum_le_sum
  intro i _hi
  calc
    y i * matVec A x i ≤ |y i * matVec A x i| := le_abs_self _
    _ = |y i| * |matVec A x i| := abs_mul _ _
    _ ≤ 1 * |matVec A x i| :=
      mul_le_mul_of_nonneg_right (abs_le.mpr (hy i)) (abs_nonneg _)
    _ = |matVec A x i| := one_mul _

/-- Taking coordinate signs attains the pseudoflow objective exactly. -/
theorem game_sign_eq_objective (A : ι → κ → ℝ) (c x : κ → ℝ) :
    game A c x (fun i => signPotential (matVec A x i)) = objective A c x := by
  unfold game objective dot oneNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  exact signPotential_mul _

/-- The last implication in C.5: a game gap bounds the actual objective gap. -/
theorem objective_gap_of_game_gap
    (A : ι → κ → ℝ) (c x x' : κ → ℝ) (y : ι → ℝ) (bound : ℝ)
    (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1)
    (hgap : game A c x (fun i => signPotential (matVec A x i)) -
      game A c x' y ≤ bound) :
    objective A c x - objective A c x' ≤ bound := by
  rw [game_sign_eq_objective] at hgap
  have hupper := game_le_objective A c x' y hy
  linarith

theorem matVec_sub (A : ι → κ → ℝ) (x x' : κ → ℝ) :
    matVec A (x - x') = matVec A x - matVec A x' := by
  funext i
  simp [matVec, mul_sub, Finset.sum_sub_distrib]

/-- Difference of one-norms is bounded by the one-norm of the difference. -/
theorem oneNorm_sub_le {α : Type*} [Fintype α] (x x' : α → ℝ) :
    oneNorm x - oneNorm x' ≤ oneNorm (x - x') := by
  unfold oneNorm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _hi
  have h := abs_add_le (x i - x' i) (x' i)
  rw [sub_add_cancel] at h
  simpa only [Pi.sub_apply] using (show |x i| - |x' i| ≤ |x i - x' i| by linarith)

/-- The graph's column-incidence bound controls the induced one-norm. -/
theorem oneNorm_matVec_le
    (A : ι → κ → ℝ) (x : κ → ℝ) (C : ℝ)
    (hcolumn : ∀ j, (∑ i, |A i j|) ≤ C) :
    oneNorm (matVec A x) ≤ C * oneNorm x := by
  unfold oneNorm matVec
  calc
    (∑ i, |∑ j, A i j * x j|) ≤ ∑ i, ∑ j, |A i j| * |x j| := by
      apply Finset.sum_le_sum
      intro i _hi
      simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun j => A i j * x j) univ)
    _ = ∑ j, (∑ i, |A i j|) * |x j| := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, C * |x j| := by
      apply Finset.sum_le_sum
      intro j _hj
      exact mul_le_mul_of_nonneg_right (hcolumn j) (abs_nonneg _)
    _ = C * ∑ j, |x j| := by rw [Finset.mul_sum]

/-- The objective perturbation bound underlying both flooring and rounding. -/
theorem objective_difference_le
    (A : ι → κ → ℝ) (c x x' : κ → ℝ) (C D : ℝ)
    (hD : 0 ≤ D) (hcolumn : ∀ j, (∑ i, |A i j|) ≤ C)
    (hcost : ∀ j, |c j| ≤ D) :
    objective A c x - objective A c x' ≤ (C + D) * oneNorm (x - x') := by
  have hnorm := oneNorm_sub_le (matVec A x) (matVec A x')
  rw [← matVec_sub] at hnorm
  have hmatrix := oneNorm_matVec_le A (x - x') C hcolumn
  have hpair := abs_dot_le c (x - x') (fun j => |(x - x') j|) D hD
    hcost (fun _j => le_rfl)
  have hlinear : dot c x - dot c x' ≤ D * oneNorm (x - x') := by
    rw [← dot_sub_right]
    exact (le_abs_self _).trans hpair
  unfold objective
  nlinarith

/-- A coordinatewise displacement bound gives a one-norm bound. -/
theorem oneNorm_le_card_mul {α : Type*} [Fintype α]
    (x : α → ℝ) (δ : ℝ) (hx : ∀ i, |x i| ≤ δ) :
    oneNorm x ≤ (Fintype.card α : ℝ) * δ := by
  unfold oneNorm
  calc
    (∑ i, |x i|) ≤ ∑ _i : α, δ := Finset.sum_le_sum (fun i _hi => hx i)
    _ = (Fintype.card α : ℝ) * δ := by simp

/-- For graph-incidence matrices, perturbing each coordinate by at most δ
changes the objective by at most 3mδ, the bound used in C.11 and A.2. -/
theorem objective_rounding_bound
    (A : ι → κ → ℝ) (c x x' : κ → ℝ) (δ : ℝ)
    (hcolumn : ∀ j, (∑ i, |A i j|) ≤ 2)
    (hcost : ∀ j, |c j| ≤ 1)
    (hcoord : ∀ j, |x j - x' j| ≤ δ) :
    objective A c x - objective A c x' ≤ 3 * (Fintype.card κ : ℝ) * δ := by
  have hobj := objective_difference_le A c x x' 2 1 (by norm_num) hcolumn hcost
  have hnorm := oneNorm_le_card_mul (x - x') δ hcoord
  nlinarith

/-- Flooring a nonnegative coordinate upwards to ν changes it by at most ν. -/
theorem positive_floor_distance (x ν : ℝ) (hx : 0 ≤ x) (hν : 0 ≤ ν) :
    |max x ν - x| ≤ ν := by
  by_cases h : x ≤ ν
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · rw [max_eq_left (le_of_not_ge h)]
    simpa using hν

/-- The positive floor preserves the box when its lower endpoint is feasible. -/
theorem positive_floor_feasible (x ν U : ℝ) (hx : x ≤ U) (hν : ν ≤ U) :
    ν ≤ max x ν ∧ max x ν ≤ U :=
  ⟨le_max_right _ _, max_le hx hν⟩

/-- Rounding down on the δ-grid preserves nonnegativity, decreases the
coordinate, and changes it by less than δ. -/
theorem round_down_properties (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) :
    0 ≤ δ * (⌊x / δ⌋ : ℝ) ∧ δ * (⌊x / δ⌋ : ℝ) ≤ x ∧
      |δ * (⌊x / δ⌋ : ℝ) - x| < δ := by
  have hfloor : (0 : ℝ) ≤ (⌊x / δ⌋ : ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (div_nonneg hx (le_of_lt hδ)))
  have hlo := mul_le_mul_of_nonneg_left (Int.floor_le (x / δ)) (le_of_lt hδ)
  have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / δ)) hδ
  have hcancel : δ * (x / δ) = x := by field_simp
  rw [hcancel] at hlo hhi
  refine ⟨mul_nonneg (le_of_lt hδ) hfloor, hlo, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  nlinarith

end ConcreteObjective

section ScalarRegularizer

/-- The scalar unnormalized relative entropy used in Appendix C. -/
def kl (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

/-- One incidence of Sherman's regularizer, before multiplication by K. -/
def psi (ν β x y : ℝ) : ℝ := x * y ^ 2 / 2 + β * x * Real.log (x / ν)

/-- The Bregman expression for the explicitly differentiated scalar formula. -/
def psiBregman (ν β x y x' y' : ℝ) : ℝ :=
  psi ν β x' y' - psi ν β x y -
    (y ^ 2 / 2 + β * (Real.log (x / ν) + 1)) * (x' - x) -
    x * y * (y' - y)

/-- Lemma C.6, as an exact real identity. -/
theorem psi_bregman_formula (ν β x y x' y' : ℝ)
    (hν : 0 < ν) (hx : 0 < x) (hx' : 0 < x') :
    psiBregman ν β x y x' y' =
      β * kl x' x + x' / 2 * (y' - y) ^ 2 + y * (y' - y) * (x' - x) := by
  unfold psiBregman psi kl
  rw [Real.log_div (ne_of_gt hx') (ne_of_gt hν),
    Real.log_div (ne_of_gt hx) (ne_of_gt hν),
    Real.log_div (ne_of_gt hx') (ne_of_gt hx)]
  ring

/-- Nonnegativity of the scalar KL expression, proved from the logarithm
inequality in mathlib, rather than postulated. -/
theorem kl_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ kl a b := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ha)
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at hmul
  have hdiv : a * (b / a - 1) = b - a := by field_simp
  rw [hdiv] at hmul
  unfold kl
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  nlinarith

end ScalarRegularizer

section LocalContraction

/-- Rounded contractions give a uniform bound on consecutive iterates.
This is the recurrence argument in Lemma C.14 (with its indices shifted by one).
-/
theorem rounded_contraction_differences
    (d : ℕ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstart : d 0 ≤ 2)
    (hstep : ∀ i, d (i + 1) ≤ d i / 16 + 4 * ρ) :
    ∀ i, d i ≤ 2 * (1 / (16 : ℝ)) ^ i + 5 * ρ := by
  intro i
  induction i with
  | zero => simpa using (show d 0 ≤ 2 + 5 * ρ by linarith)
  | succ i ih =>
    have hs := hstep i
    rw [pow_succ]
    nlinarith

/-- The x-signal error bound after the rounded iteration, before substituting
n-dependent values for ρ and the geometric tail. -/
theorem x_signal_error_bound (ρ d tail err : ℝ)
    (hd : d ≤ 2 * tail + 5 * ρ)
    (herr : err ≤ 192 * ρ + 12 * d) :
    err ≤ 252 * ρ + 24 * tail := by
  linarith

/-- The last numerical comparison in the x-coordinate bound of C.14. -/
theorem x_signal_accuracy (n ρ tail err : ℝ) (hn : 0 < n)
    (hρ : ρ = 1 / (262144 * n ^ 3))
    (htail : tail ≤ 1 / (1048576 * n ^ 3))
    (herr : err ≤ 252 * ρ + 24 * tail) :
    err ≤ 1 / (512 * n ^ 3) := by
  rw [hρ] at herr
  have hpos : 0 < n ^ 3 := pow_pos hn 3
  have hbudget : 252 * (1 / (262144 * n ^ 3)) +
      24 * (1 / (1048576 * n ^ 3)) ≤ 1 / (512 * n ^ 3) := by
    field_simp
    all_goals nlinarith [sq_nonneg n, pow_pos hn 3]
  linarith

/-- The y-signal budget in C.14. -/
theorem y_signal_accuracy (n ρ err : ℝ) (hn : 0 < n)
    (hρ : ρ = 1 / (262144 * n ^ 3))
    (herr : err ≤ 48 * n ^ 2 * ρ) :
    err ≤ 1 / (4096 * n) := by
  rw [hρ] at herr
  have hbudget : 48 * n ^ 2 * (1 / (262144 * n ^ 3)) ≤ 1 / (4096 * n) := by
    field_simp
    all_goals nlinarith [sq_nonneg n, pow_pos hn 3]
  exact herr.trans hbudget

end LocalContraction

section ObjectiveBudget

/-- The final rounding budget in A.2; all constants are exact rationals. -/
theorem final_objective_error
    (X Fstar Faverage Fout : ℝ) (hX : 1 ≤ X)
    (haverage : Faverage - Fstar ≤ X / 16 + 1 / 25)
    (hround : Fout - Faverage ≤ 3 / 4096) :
    Fout < Fstar + X / 8 := by
  linarith

/-- Combining the path comparator with optimization and rounding gives the
negative objective value used in the sampling argument. -/
theorem local_pseudoflow_objective
    (X Fstar Faverage Fout : ℝ) (hX : 1 ≤ X)
    (hcomparator : Fstar ≤ -(3 * X / 8))
    (haverage : Faverage - Fstar ≤ X / 16 + 1 / 25)
    (hround : Fout - Faverage ≤ 3 / 4096) :
    Fout ≤ -X / 4 := by
  have herror := final_objective_error X Fstar Faverage Fout hX haverage hround
  linarith

end ObjectiveBudget

end

end CongestBroadcast.Optimization
