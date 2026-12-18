import Congest.AccurateSteps

/-!
Lemma C.14 for finite-precision responses that may depend on their rational
input representation. The certificates describe the computed responses;
they do not require a rounding function on arbitrary exact real numbers.
-/

namespace Congest.CertifiedTrace

open Finset Real Set
open CongestBroadcast.Optimization
open MirrorProx LocalSteps ApproximateSteps AccurateSteps

noncomputable section
variable {V J : Type*} [Fintype V] [Fintype J]

structure Trace (ν ρ : ℝ) (U sx : J → ℝ) (sy : V → ℝ) (A : V → J → ℝ) where
  x : ℕ → J → ℝ
  y : ℕ → V → ℝ
  y_zero : y 0 = 0
  x_mem : ∀ t j, ν ≤ x t j ∧ x t j ≤ U j
  y_mem : ∀ t v, |y t v| ≤ 1
  x_error : ∀ t j, |log (x t j) - log (blockX ν U sx A (y t) j)| ≤ ρ
  y_error : ∀ t v, |y (t+1) v - blockY sy A (x t) v| ≤ ρ
  x_left : ∀ t j, blockX ν U sx A (y t) j = ν → x t j = ν
  x_right : ∀ t j, blockX ν U sx A (y t) j = U j → x t j = U j
  y_left : ∀ t v, blockY sy A (x t) v = -1 → y (t+1) v = -1
  y_right : ∀ t v, blockY sy A (x t) v = 1 → y (t+1) v = 1

variable {ν ρ : ℝ} {U sx : J → ℝ} {sy : V → ℝ} {A : V → J → ℝ}

theorem block_error (T : Trace ν ρ U sx sy A) (hν : 0 < ν)
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (t : ℕ) (v : V) :
    |T.y (t+1) v - blockT ν U sx sy A (T.y t) v| ≤ 2*ρ := by
  apply rounded_block_error (rX := T.x t) hrow
  · intro j
    exact hν.trans_le (T.x_mem t j).1
  · exact T.x_error t
  · exact T.y_error t

theorem consecutive_difference (T : Trace ν ρ U sx sy A) (hν : 0 < ν) (hρ : 0 ≤ ρ)
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (hcol : ∀ j, 0 < ∑ v, |A v j|) :
    ∀ t v, |T.y (t+1) v - T.y t v| ≤ 2*(1/(16:ℝ))^t+5*ρ := by
  intro t
  induction t with
  | zero =>
    intro v
    have h := T.y_mem 1 v
    rw [T.y_zero]
    simp only [Pi.zero_apply,sub_zero,pow_zero,mul_one]
    linarith
  | succ t ih =>
    intro v
    have h0 := block_error T hν hrow t v
    have h1 := block_error T hν hrow (t+1) v
    have hc := blockT_contraction (ν := ν) (U := U) (sx := sx) (sy := sy)
      hrow hcol (T.y_mem (t+1)) (T.y_mem t) ih v
    have ht1 := abs_sub_le (T.y (t+2) v) (blockT ν U sx sy A (T.y (t+1)) v) (T.y (t+1) v)
    have ht2 := abs_sub_le (blockT ν U sx sy A (T.y (t+1)) v)
      (blockT ν U sx sy A (T.y t) v) (T.y (t+1) v)
    have h0' : |blockT ν U sx sy A (T.y t) v - T.y (t+1) v| ≤ 2*ρ := by
      rwa [abs_sub_comm]
    rw [pow_succ]
    nlinarith

def correctionX (T : Trace ν ρ U sx sy A) (t : ℕ) (j : J) : ℝ :=
  sx j + 96*(∑ v, |A v j|)*(log (T.x t j)-log (blockX ν U sx A (T.y t) j)) +
    3*∑ v, |A v j| *((T.y (t+1) v)^2-(T.y t v)^2)

def correctionY (T : Trace ν ρ U sx sy A) (t : ℕ) (v : V) : ℝ :=
  sy v + 6*(∑ j, |A v j| *T.x t j)*(T.y (t+1) v-blockY sy A (T.x t) v)

theorem corrected_X_response (T : Trace ν ρ U sx sy A) (hν : 0 < ν)
    (hU : ∀ j, ν ≤ U j) (hcol : ∀ j, 0 < ∑ v, |A v j|) (t : ℕ) :
    blockX ν U (correctionX T t) A (T.y (t+1)) = T.x t := by
  funext j
  exact corrected_X hν (hU j) (hcol j) (T.x_mem t j) (T.x_left t j) (T.x_right t j)

theorem corrected_Y_response (T : Trace ν ρ U sx sy A) (hν : 0 < ν)
    (hrow : ∀ v, 0 < ∑ j, |A v j|) (t : ℕ) :
    blockY (correctionY T t) A (T.x t) = T.y (t+1) := by
  funext v
  have hσ := weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v)
    (fun j => hν.trans_le (T.x_mem t j).1)
  exact corrected_Y hσ (abs_le.mp (T.y_mem (t+1) v)) (T.y_left t v) (T.y_right t v)

theorem correction_accurate (T : Trace ν ρ U sx sy A)
    {n : ℝ} (hν : 0 < ν) (hn : 0 < n) (hρ : ρ = 1/(262144*n^3))
    (hUhigh : ∀ j, U j ≤ 4*n)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2*n)
    (t : ℕ) (ht : (1/(16:ℝ))^t ≤ 1/(1048576*n^3)) :
    AccurateError n (pack sx sy-pack (correctionX T t) (correctionY T t)) := by
  have hρnonneg : 0 ≤ ρ := by rw [hρ]; positivity
  have hdiff := consecutive_difference T hν hρnonneg hrow hcol t
  constructor
  · intro j
    change |sx j-correctionX T t j| ≤ epsX n
    rw [abs_sub_comm]
    have hb := x_correction_bound (s := sx j) (r := T.x t j)
      (x := blockX ν U sx A (T.y t) j) (w := fun v => |A v j|)
      (y := T.y t) (y' := T.y (t+1)) (fun v => abs_nonneg (A v j))
      (hcolUpper j) hρnonneg (show 0 ≤ 2*(1/(16:ℝ))^t+5*ρ by positivity)
      (T.x_error t j) (T.y_mem t) (T.y_mem (t+1)) hdiff
    change |correctionX T t j-sx j| ≤ 192*ρ+12*(2*(1/(16:ℝ))^t+5*ρ) at hb
    have hb' : |correctionX T t j-sx j| ≤ 252*ρ+24*(1/(16:ℝ))^t := by linarith
    exact x_signal_accuracy n ρ ((1/(16:ℝ))^t) _ hn hρ ht hb'
  · intro v
    change |sy v-correctionY T t v| ≤ epsY n
    rw [abs_sub_comm]
    have hx : ∀ j, 0 < T.x t j := fun j => hν.trans_le (T.x_mem t j).1
    have hσ := weighted_sum_pos (fun j => abs_nonneg (A v j)) (hrow v) hx
    have hσupper : (∑ j, |A v j| *T.x t j) ≤ 8*n^2 := by
      calc
        _ ≤ ∑ j, |A v j| *(4*n) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left ((T.x_mem t j).2.trans (hUhigh j)) (abs_nonneg _)
        _ = (∑ j, |A v j|)*(4*n) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2*n)*(4*n) := mul_le_mul_of_nonneg_right (hrowUpper v) (by positivity)
        _ = 8*n^2 := by ring
    have hb := y_correction_bound (s := sy v) hσ.le (T.y_error t v)
    change |correctionY T t v-sy v| ≤ 6*(∑ j, |A v j| *T.x t j)*ρ at hb
    have hm := mul_le_mul_of_nonneg_right hσupper hρnonneg
    have hb' : |correctionY T t v-sy v| ≤ 48*n^2*ρ := by nlinarith
    exact y_signal_accuracy n ρ _ hn hρ hb'

/-- The certificate yields an actual small-error proximal step. The caller
must instantiate `T` with its computed rational trace; no trace is axiomatized. -/
def stepResult (T : Trace ν ρ U sx sy A)
    {n : ℝ} (hν : 0 < ν) (hn : 0 < n) (hρ : ρ = 1/(262144*n^3))
    (hU : ∀ j, ν ≤ U j) (hUhigh : ∀ j, U j ≤ 4*n)
    (hcol : ∀ j, 0 < ∑ v, |A v j|) (hrow : ∀ v, 0 < ∑ j, |A v j|)
    (hcolUpper : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hrowUpper : ∀ v, (∑ j, |A v j|) ≤ 2*n)
    (t : ℕ) (ht : (1/(16:ℝ))^t ≤ 1/(1048576*n^3))
    (w ξ : State J V) (hsignal : pack sx sy = gradient ν A w-ξ) :
    StepResult ν n A U w ξ := by
  let s' := pack (correctionX T t) (correctionY T t)
  refine ⟨pack (T.x t) (T.y (t+1)), pack sx sy-s', ⟨T.x_mem t,T.y_mem (t+1)⟩, ?_, ?_⟩
  · exact correction_accurate T hν hn hρ hUhigh hcol hrow hcolUpper hrowUpper t ht
  · apply fixed_block_prox_minimizer hν A U (correctionX T t) (correctionY T t)
      hU hcol hrow w (pack (T.x t) (T.y (t+1))) (ξ+(pack sx sy-s'))
    · change s' = gradient ν A w-(ξ+(pack sx sy-s'))
      rw [hsignal]
      ext i
      simp only [Pi.sub_apply,Pi.add_apply]
      ring
    · exact (corrected_X_response T hν hU hcol t).symm
    · exact (corrected_Y_response T hν hrow t).symm

end
end Congest.CertifiedTrace
