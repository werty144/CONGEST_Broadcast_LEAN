import Congest.Comparator
import Congest.Doubling

/-!+Integer-valued parameters for an executable variant of the paper's schedule.
The binary ceiling logarithm replaces ceilings of real logarithms. This only
changes absolute constants. The bounds below are explicit natural-number
round budgets; they do not by themselves certify a network implementation.
-/

namespace Congest.Parameters

open Real

def logSize (n : ℕ) : ℕ := Nat.clog 2 n
def cap (n : ℕ) : ℕ := 64 * (logSize n + 1)
def phases (a n : ℕ) : ℕ := 32 * (a + 2) * logSize n
def iterations (n H : ℕ) : ℕ := 131072 * H * logSize n
def alternations (n : ℕ) : ℕ := logSize n + 6

theorem logSize_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logSize n :=
  Nat.clog_pos (by omega) hn

theorem log_nat_le_clog {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) ≤ (logSize n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ logSize n := by
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) n
  have htwo : log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  calc
    log (n : ℝ) ≤ log ((2 : ℝ) ^ logSize n) := Real.log_le_log hnR hpow
    _ = (logSize n : ℝ) * log (2 : ℝ) := Real.log_pow _ _
    _ ≤ (logSize n : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (logSize n))

theorem clog_le_three_log {n : ℕ} (hn : 2 ≤ n) :
    (logSize n : ℝ) ≤ 3 * log (n : ℝ) := by
  have hc : 1 ≤ logSize n := logSize_pos hn
  have hp : (2 : ℝ) ^ (logSize n - 1) < n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega : 1 < n)
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (logSize n - 1)) hp
  rw [Real.log_pow] at hl
  rw [Nat.cast_sub hc, Nat.cast_one] at hl
  have ht := Comparator.log_n_ge_two_thirds (show (2 : ℝ) ≤ 2 by norm_num)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnlog := Comparator.log_n_ge_two_thirds hnR
  have hcR : (0 : ℝ) ≤ (logSize n : ℝ) - 1 := by
    have h : (1 : ℝ) ≤ logSize n := by exact_mod_cast hc
    linarith
  have hm := mul_le_mul_of_nonneg_left ht hcR
  nlinarith

theorem cap_ge_log {n : ℕ} (hn : 0 < n) :
    64 * log (2 * (n : ℝ)) ≤ (cap n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := log_nat_le_clog hn
  have ht : log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hnR)]
  unfold cap
  push_cast
  linarith

theorem phases_ge_log {n a : ℕ} (hn : 0 < n) :
    32 * ((a : ℝ) + 2) * log (n : ℝ) ≤ (phases a n : ℝ) := by
  unfold phases
  push_cast
  exact mul_le_mul_of_nonneg_left (log_nat_le_clog hn) (by positivity)

theorem iterations_ge_log {n H : ℕ} (hn : 0 < n) :
    131072 * (H : ℝ) * log (n : ℝ) ≤ (iterations n H : ℝ) := by
  unfold iterations
  push_cast
  exact mul_le_mul_of_nonneg_left (log_nat_le_clog hn) (by positivity)

theorem iterations_pos {n H : ℕ} (hn : 2 ≤ n) (hH : 0 < H) :
    0 < iterations n H := by
  unfold iterations
  exact Nat.mul_pos (Nat.mul_pos (by decide) hH) (logSize_pos hn)

theorem cap_le {n : ℕ} (hn : 2 ≤ n) : cap n ≤ 128 * logSize n := by
  have hc := logSize_pos hn
  unfold cap
  omega

/-- Four setup exchanges and two exchanges for every rounded block pair,
twice per mirror-prox iteration. -/
def optimizerRounds (n H : ℕ) : ℕ := 2 * iterations n H * (4 + 2 * alternations n)

/-- Coloring, optimizer, three capped path traversals and the tree check. -/
def buildRounds (n R H : ℕ) : ℕ := 1 + optimizerRounds n H + 24 * H * cap n + 2 * R

def deliveryRounds (n H guess : ℕ) : ℕ := cap n * (8 * H + 16 * guess)

def attemptRounds (a n R H guess : ℕ) : ℕ :=
  phases a n * (buildRounds n R H + deliveryRounds n H guess) + 2 * R

def budget (a n : ℕ) : ℕ := 4294967296 * (a + 2) * (logSize n)^3

theorem optimizerRounds_le {n H : ℕ} (hn : 2 ≤ n) :
    optimizerRounds n H ≤ 4718592 * H * (logSize n)^2 := by
  have hc := logSize_pos hn
  have ha : 4 + 2 * alternations n ≤ 18 * logSize n := by unfold alternations; omega
  calc
    optimizerRounds n H ≤ 2 * iterations n H * (18 * logSize n) :=
      Nat.mul_le_mul_left _ ha
    _ = 4718592 * H * (logSize n)^2 := by unfold iterations; ring

theorem buildRounds_le {n R H : ℕ} (hn : 2 ≤ n) (hH : 0 < H) (hR : R ≤ H) :
    buildRounds n R H ≤ 8388608 * H * (logSize n)^2 := by
  have ho := optimizerRounds_le (H := H) hn
  have hb := cap_le hn
  have hc := logSize_pos hn
  have hc2 : logSize n ≤ (logSize n)^2 := by nlinarith
  have hHc : H ≤ H * (logSize n)^2 := by nlinarith
  have hprod := Nat.mul_le_mul_left (24 * H) hb
  unfold buildRounds
  nlinarith

theorem attemptRounds_le {a n R H guess : ℕ} (hn : 2 ≤ n) (hH : 0 < H)
    (hR : R ≤ H) (hRg : R ≤ guess) (hHg : H ≤ 4 * guess) :
    attemptRounds a n R H guess ≤ budget a n * guess := by
  have hbuild := buildRounds_le hn hH hR
  have hcap := cap_le hn
  have hc := logSize_pos hn
  have hc2 : logSize n ≤ (logSize n)^2 := by nlinarith
  have hdelivery : deliveryRounds n H guess ≤ 6144 * guess * logSize n := by
    unfold deliveryRounds
    calc
      cap n * (8 * H + 16 * guess) ≤ (128 * logSize n) * (48 * guess) :=
        Nat.mul_le_mul hcap (by omega)
      _ = 6144 * guess * logSize n := by ring
  have hphase : buildRounds n R H + deliveryRounds n H guess ≤
      67108864 * guess * (logSize n)^2 := by
    have hh := Nat.mul_le_mul_right ((logSize n)^2) (Nat.mul_le_mul_left 8388608 hHg)
    nlinarith
  have htotal := Nat.mul_le_mul_left (phases a n) hphase
  have hbound : guess ≤ (a+2) * guess * (logSize n)^3 := by
    have hp : 1 ≤ (logSize n)^3 := Nat.one_le_pow _ _ (by omega)
    calc
      guess = 1*guess*1 := by ring
      _ ≤ (a+2)*guess*(logSize n)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right guess (by omega)) hp
  unfold attemptRounds budget phases
  unfold phases at htotal
  nlinarith

/-- Conversion of the binary-log budget back to the natural-log expression
in the main theorem, with an explicit constant. -/
theorem budget_le_log_cube {a n : ℕ} (hn : 2 ≤ n) :
    (budget a n : ℝ) ≤ 115964116992 * ((a:ℝ)+2) * (log (n:ℝ))^3 := by
  have hc := clog_le_three_log hn
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (logSize n)) hc 3
  unfold budget
  push_cast
  calc
    4294967296 * ((a:ℝ)+2) * (logSize n:ℝ)^3 ≤
        4294967296 * ((a:ℝ)+2) * (3*log (n:ℝ))^3 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 115964116992 * ((a:ℝ)+2) * (log (n:ℝ))^3 := by ring

end Congest.Parameters
