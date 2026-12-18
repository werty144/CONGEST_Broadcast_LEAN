import Congest.Pseudoflow
import Congest.ApproximateSteps
import Congest.Grids

/-!
# Accurate local steps and an actual mirror-prox run

This file assembles the rounded alternating iterations, corrected signals,
finite grids and global block optimality. It constructs the proximal steps
rather than assuming their existence.
-/

namespace Congest.AccurateSteps

open Finset Real Set
open CongestBroadcast.Optimization
open Congest.MirrorProx
open Congest.LocalSteps
open Congest.ApproximateSteps

noncomputable section

/-- The rounded step uses t+1 repetitions, where t is this exponent. -/
def tailExponent (n : ℕ) : ℕ := Nat.clog 2 n + 5

/-- The paper's Gamma=ceil(log2 n)+6 meets the required geometric-tail bound. -/
theorem geometric_tail {n : ℕ} (hn : 1 ≤ n) :
    (1 / (16 : ℝ)) ^ tailExponent n ≤ 1 / (1048576 * (n : ℝ) ^ 3) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
  have hpow4 := pow_le_pow_left₀ (le_of_lt hnpos) hpow 4
  have h34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hnR (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    nlinarith
  have hpowid : ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 = (16 : ℝ) ^ Nat.clog 2 n := by
    calc
      _ = (2 : ℝ) ^ (Nat.clog 2 n * 4) := (pow_mul _ _ _).symm
      _ = (2 : ℝ) ^ (4 * Nat.clog 2 n) := by rw [Nat.mul_comm]
      _ = ((2 : ℝ) ^ 4) ^ Nat.clog 2 n := pow_mul _ _ _
      _ = _ := by norm_num
  have hden : 1048576 * (n : ℝ) ^ 3 ≤ (16 : ℝ) ^ tailExponent n := by
    unfold tailExponent
    rw [pow_add]
    norm_num
    rw [← hpowid]
    nlinarith
  have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1048576 * (n : ℝ) ^ 3) hden
  simpa only [one_div_pow] using h

variable {V J : Type*} [Fintype V] [Fintype J]

def outputX {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) (t : ℕ) : J → ℝ :=
  roundedX R sx A (iterates R sx sy A t)

def outputY {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) (t : ℕ) : V → ℝ :=
  iterates R sx sy A (t + 1)

def correctionX {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) (t : ℕ) (j : J) : ℝ :=
  sx j + 96 * (∑ v, |A v j|) *
      (log (outputX R sx sy A t j) - log (blockX ν U sx A (iterates R sx sy A t) j)) +
    3 * ∑ v, |A v j| * ((outputY R sx sy A t v) ^ 2 - (iterates R sx sy A t v) ^ 2)

def correctionY {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) (t : ℕ) (v : V) : ℝ :=
  sy v + 6 * (∑ j, |A v j| * outputX R sx sy A t j) *
    (outputY R sx sy A t v - blockY sy A (outputX R sx sy A t) v)

theorem output_feasible
    {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (hν : 0 < ν) (hU : ∀ j, ν ≤ U j)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) (t : ℕ) :
    pack (outputX R sx sy A t) (outputY R sx sy A t) ∈ box ν U := by
  constructor
  · exact roundedX_mem R hν hU (iterates R sx sy A t)
  · exact iterates_mem R (t + 1)

/-- The corrected primal signal makes the actual rounded output an exact block response. -/
theorem corrected_output_X
    {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (hν : 0 < ν) (hU : ∀ j, ν ≤ U j)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (t : ℕ) :
    blockX ν U (correctionX R sx sy A t) A (outputY R sx sy A t) = outputX R sx sy A t := by
  funext j
  apply corrected_X hν (hU j) (hcol j)
    (roundedX_mem R hν hU (iterates R sx sy A t) j)
  · intro h
    change R.roundX j (X ν (U j) (sx j) (fun v => |A v j|) (iterates R sx sy A t)) = ν
    rw [h, R.x_left]
  · intro h
    change R.roundX j (X ν (U j) (sx j) (fun v => |A v j|) (iterates R sx sy A t)) = U j
    rw [h, R.x_right]

/-- The corrected dual signal makes the actual rounded output an exact block response. -/
theorem corrected_output_Y
    {ν ρ : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (hν : 0 < ν) (hU : ∀ j, ν ≤ U j)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ)
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (t : ℕ) :
    blockY (correctionY R sx sy A t) A (outputX R sx sy A t) = outputY R sx sy A t := by
  funext v
  have hx : ∀ j, 0 < outputX R sx sy A t j := fun j =>
    hν.trans_le (roundedX_mem R hν hU (iterates R sx sy A t) j).1
  have hσ := weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v) hx
  apply corrected_Y hσ (abs_le.mp (iterates_mem R (t + 1) v))
  · intro h
    change R.roundY v (clip (-1) 1 (sy v / (6 * ∑ j, |A v j| * outputX R sx sy A t j))) = -1
    rw [h, R.y_left]
  · intro h
    change R.roundY v (clip (-1) 1 (sy v / (6 * ∑ j, |A v j| * outputX R sx sy A t j))) = 1
    rw [h, R.y_right]

/-- The two corrected signals meet the exact coordinate accuracies of C.1. -/
theorem correction_accurate
    {ν ρ n : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (hν : 0 < ν) (hn : 0 < n) (hρ : ρ = 1 / (262144 * n ^ 3))
    (hU : ∀ j, ν ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * n)
    (sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2 * n)
    (t : ℕ) (ht : (1 / (16 : ℝ)) ^ t ≤ 1 / (1048576 * n ^ 3)) :
    AccurateError n (pack sx sy - pack (correctionX R sx sy A t) (correctionY R sx sy A t)) := by
  have hρnonneg : 0 ≤ ρ := by rw [hρ]; positivity
  have hdiff := iterates_difference (sx := sx) (sy := sy) (A := A) R hν hρnonneg hU hrow hcol t
  have hprev := iterates_mem (sx := sx) (sy := sy) (A := A) R t
  have hnext := iterates_mem (sx := sx) (sy := sy) (A := A) R (t + 1)
  constructor
  · intro j
    change |sx j - correctionX R sx sy A t j| ≤ epsX n
    rw [abs_sub_comm]
    have hxerr := R.x_error j (blockX ν U sx A (iterates R sx sy A t) j) (X_mem hν (hU j))
    have hb := x_correction_bound (s := sx j) (r := outputX R sx sy A t j)
      (x := blockX ν U sx A (iterates R sx sy A t) j)
      (w := fun v => |A v j|) (y := iterates R sx sy A t) (y' := outputY R sx sy A t)
      (fun v => abs_nonneg (A v j)) (hcolUpper j) hρnonneg
      (show 0 ≤ 2 * (1 / (16 : ℝ)) ^ t + 5 * ρ by positivity) hxerr hprev hnext hdiff
    change |correctionX R sx sy A t j - sx j| ≤ 192 * ρ + 12 * (2 * (1 / (16 : ℝ)) ^ t + 5 * ρ) at hb
    have hb' : |correctionX R sx sy A t j - sx j| ≤ 252 * ρ + 24 * (1 / (16 : ℝ)) ^ t := by linarith
    exact x_signal_accuracy n ρ ((1 / (16 : ℝ)) ^ t) _ hn hρ ht hb'
  · intro v
    change |sy v - correctionY R sx sy A t v| ≤ epsY n
    rw [abs_sub_comm]
    have hx : ∀ j, 0 < outputX R sx sy A t j := fun j =>
      hν.trans_le (roundedX_mem R hν hU (iterates R sx sy A t) j).1
    have hσ := weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v) hx
    have hσupper : (∑ j, |A v j| * outputX R sx sy A t j) ≤ 8 * n ^ 2 := by
      calc
        _ ≤ ∑ j, |A v j| * (4 * n) := by
          apply Finset.sum_le_sum
          intro j _hj
          exact mul_le_mul_of_nonneg_left
            ((roundedX_mem R hν hU (iterates R sx sy A t) j).2.trans (hUhigh j)) (abs_nonneg _)
        _ = (∑ j, |A v j|) * (4 * n) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * n) * (4 * n) := mul_le_mul_of_nonneg_right (hrowUpper v) (by positivity)
        _ = 8 * n ^ 2 := by ring
    have hyerr := R.y_error v (blockY sy A (outputX R sx sy A t) v) (blockY_mem _ _ _ _)
    have hb := y_correction_bound (s := sy v) hσ.le hyerr
    change |correctionY R sx sy A t v - sy v| ≤ 6 * (∑ j, |A v j| * outputX R sx sy A t j) * ρ at hb
    have hm := mul_le_mul_of_nonneg_right hσupper hρnonneg
    have hb' : |correctionY R sx sy A t v - sy v| ≤ 48 * n ^ 2 * ρ := by nlinarith
    exact y_signal_accuracy n ρ _ hn hρ hb'

/-- An actual feasible proximal result and its small gradient perturbation. -/
structure StepResult (ν n : ℝ) (A : V → J → ℝ) (U : J → ℝ) (w ξ : State J V) where
  point : State J V
  error : State J V
  feasible : point ∈ box ν U
  accurate : AccurateError n error
  minimizes : IsMinOn
    (fun u => dot (ξ + error) u + bregman (phi ν A) (gradient ν A) w u) (box ν U) point

/-- Full C.14 analytic construction from a specified rounding map. -/
def stepFromRounding
    {ν ρ n : ℝ} {U : J → ℝ} (R : Rounding (V := V) ν ρ U)
    (hν : 0 < ν) (hn : 0 < n) (hρ : ρ = 1 / (262144 * n ^ 3))
    (hU : ∀ j, ν ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * n)
    (A : V → J → ℝ)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2 * n)
    (t : ℕ) (ht : (1 / (16 : ℝ)) ^ t ≤ 1 / (1048576 * n ^ 3))
    (w ξ : State J V) : StepResult ν n A U w ξ := by
  let s := gradient ν A w - ξ
  let sx := primal s
  let sy := dual s
  let p := pack (outputX R sx sy A t) (outputY R sx sy A t)
  let s' := pack (correctionX R sx sy A t) (correctionY R sx sy A t)
  have heta : pack sx sy = s := by funext i; cases i <;> rfl
  refine ⟨p, s - s', output_feasible R hν hU sx sy A t, ?_, ?_⟩
  · rw [← heta]
    exact correction_accurate R hν hn hρ hU hUhigh sx sy A hcol hrow hcolUpper hrowUpper t ht
  · apply fixed_block_prox_minimizer hν A U (correctionX R sx sy A t) (correctionY R sx sy A t)
      hU hcol hrow w p (ξ + (s - s'))
    · change s' = gradient ν A w - (ξ + (s - s'))
      dsimp [s]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    · exact (corrected_output_X R hν hU sx sy A hcol t).symm
    · exact (corrected_output_Y R hν hU sx sy A hrow t).symm

/-- The finite grids have distinct lower and upper endpoints under the paper's
capacity assumptions. -/
theorem grid_floor_lt_one {n : ℕ} (hn : 1 ≤ n) : Grids.nu n < 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hnR
  unfold Grids.nu
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 64 * (n : ℝ) ^ 4)).2
  nlinarith

/-- A fully specified accurate step: explicit finite grids and exactly
ceil(log2 n)+6 rounded alternating repetitions. -/
def gridStep
    (n : ℕ) (hn : 2 ≤ n) (A : V → J → ℝ) (U : J → ℝ)
    (hUlow : ∀ j, 1 ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * (n : ℝ))
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2 * (n : ℝ))
    (w ξ : State J V) : StepResult (Grids.nu n) (n : ℝ) A U w ξ := by
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hlo : ∀ j, Grids.nu n < U j := fun j =>
    (grid_floor_lt_one (by omega : 1 ≤ n)).trans_le (hUlow j)
  let R := Grids.rounding (V := V) n hnpos U hlo hUhigh
  exact stepFromRounding R (Grids.nu_pos hnpos) hnRpos rfl (fun j => (hlo j).le) hUhigh
    A hcol hrow hcolUpper hrowUpper (tailExponent n) (geometric_tail (by omega)) w ξ

/-- Recursive full iterates of mirror-prox, using the actual accurate-step
function supplied as data. -/
def fullIterates
    {ν n : ℝ} {A : V → J → ℝ} {U : J → ℝ}
    (step : ∀ w ξ, StepResult ν n A U w ξ) (c : J → ℝ) : ℕ → State J V
  | 0 => pack (fun _j => ν) (fun _v => 0)
  | t + 1 =>
    let w := fullIterates step c t
    let z := (step w (gameGradient A c w)).point
    (step w (gameGradient A c z)).point

def halfStep
    {ν n : ℝ} {A : V → J → ℝ} {U : J → ℝ}
    (step : ∀ w ξ, StepResult ν n A U w ξ) (c : J → ℝ) (t : ℕ) :=
  step (fullIterates step c t) (gameGradient A c (fullIterates step c t))

def secondStep
    {ν n : ℝ} {A : V → J → ℝ} {U : J → ℝ}
    (step : ∀ w ξ, StepResult ν n A U w ξ) (c : J → ℝ) (t : ℕ) :=
  step (fullIterates step c t) (gameGradient A c (halfStep step c t).point)

/-- Construction of all of the proof-bearing Run fields by recursion. -/
def runFromStep
    {ν n : ℝ} {A : V → J → ℝ} {U : J → ℝ}
    (step : ∀ w ξ, StepResult ν n A U w ξ) (c : J → ℝ)
    (hU : ∀ j, ν ≤ U j) (N : ℕ) : Pseudoflow.Run ν n A c U N where
  w := fullIterates step c
  z := fun t => (halfStep step c t).point
  e := fun t => (halfStep step c t).error
  e' := fun t => (secondStep step c t).error
  feasible_w t _ht := by
    cases t with
    | zero => exact ⟨fun j => ⟨le_rfl, hU j⟩, fun _v => by norm_num [fullIterates, dual, pack]⟩
    | succ t => exact (secondStep step c t).feasible
  feasible_z t _ht := (halfStep step c t).feasible
  initial := rfl
  error_e t _ht := (halfStep step c t).accurate
  error_e' t _ht := (secondStep step c t).accurate
  first t _ht := (halfStep step c t).minimizes
  second t _ht := (secondStep step c t).minimizes

/-- The actual finite-grid mirror-prox run. There is no optimizer oracle in
this definition: its two steps are the rounded alternating construction. -/
def gridRun
    (n : ℕ) (hn : 2 ≤ n) (A : V → J → ℝ) (c U : J → ℝ)
    (hUlow : ∀ j, 1 ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * (n : ℝ))
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2 * (n : ℝ))
    (N : ℕ) : Pseudoflow.Run (Comparator.nu (n : ℝ)) (n : ℝ) A c U N :=
  runFromStep (gridStep n hn A U hUlow hUhigh hcol hrow hcolUpper hrowUpper) c
    (fun j => ((grid_floor_lt_one (by omega : 1 ≤ n)).trans_le (hUlow j)).le) N

/-- The exact iteration count from A.2. -/
def iterationCount (n : ℕ) (H : ℝ) : ℕ := ⌈131072 * H * log (n : ℝ)⌉₊

theorem iterationCount_pos {n : ℕ} {H : ℝ} (hn : 2 ≤ n) (hH : 1 ≤ H) :
    0 < iterationCount n H := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Comparator.log_n_ge_two_thirds hnR
  unfold iterationCount
  apply Nat.ceil_pos.mpr
  positivity

theorem iterationCount_ge (n : ℕ) (H : ℝ) :
    131072 * H * log (n : ℝ) ≤ (iterationCount n H : ℝ) := Nat.le_ceil _

/-- A.2's objective guarantee for the fully constructed optimizer, not for an
assumed run or assumed local-optimization oracle. The graph-to-matrix bounds
and the integral path comparator are its only mathematical hypotheses. -/
theorem concrete_optimizer_bound
    (n : ℕ) (hn : 2 ≤ n) {H X : ℝ} (hH : 1 ≤ H) (hX : 1 ≤ X)
    (A : V → J → ℝ) (c U : J → ℝ)
    (hUlow : ∀ j, 1 ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * (n : ℝ))
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2 * (n : ℝ))
    (hcost : ∀ j, |c j| ≤ 1)
    (hJ : (Fintype.card J : ℝ) ≤ (n : ℝ) ^ 2) (hV : (Fintype.card V : ℝ) ≤ n)
    (xstar : J → ℕ) (hstar : ∀ j, (xstar j : ℝ) ≤ U j)
    (hmass : (∑ j, (xstar j : ℝ)) ≤ (H + 1) * X)
    (hcomparator : objective A c (fun j => (xstar j : ℝ)) ≤ -(3 * X / 8)) :
    let run := gridRun n hn A c U hUlow hUhigh hcol hrow hcolUpper hrowUpper (iterationCount n H)
    objective A c (Pseudoflow.rounded (n : ℝ) (primal run.average)) ≤ -X / 4 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Pseudoflow.local_pseudoflow_bound hnR hH hX A c U hUlow hUhigh hcolUpper hcost hJ hV
    (iterationCount n H) (iterationCount_pos hn hH) (iterationCount_ge n H)
    (gridRun n hn A c U hUlow hUhigh hcol hrow hcolUpper hrowUpper (iterationCount n H))
    xstar hstar hmass hcomparator

/-- The fully constructed optimizer also preserves every original capacity. -/
theorem concrete_optimizer_feasible
    (n : ℕ) (hn : 2 ≤ n) {H : ℝ} (hH : 1 ≤ H)
    (A : V → J → ℝ) (c U : J → ℝ)
    (hUlow : ∀ j, 1 ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * (n : ℝ))
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2 * (n : ℝ)) :
    let run := gridRun n hn A c U hUlow hUhigh hcol hrow hcolUpper hrowUpper (iterationCount n H)
    ∀ j, 0 ≤ Pseudoflow.rounded (n : ℝ) (primal run.average) j ∧
      Pseudoflow.rounded (n : ℝ) (primal run.average) j ≤ U j := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Pseudoflow.rounded_feasible hnR
    (gridRun n hn A c U hUlow hUhigh hcol hrow hcolUpper hrowUpper (iterationCount n H))
    (iterationCount_pos hn hH)

end
end Congest.AccurateSteps
