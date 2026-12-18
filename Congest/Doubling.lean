import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# The doubling argument in Appendix A.5

This file proves the integer arithmetic and probability reduction for the
outer loop.  In particular, summing the attempts does not cost an additional
logarithmic factor.

It does **not** assert the existence of a CONGEST algorithm.  Bounds on the
cost of an attempt, the stopping index, and its conditional failure
probability are explicit hypotheses; proving that the paper's implementation
satisfies them is a separate obligation.
-/

namespace Congest.Doubling

open scoped BigOperators ENNReal

/-- The guess in attempt `j`, starting from `a`. -/
def guess (a : ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => 2 * guess a j

@[simp] theorem guess_zero (a : ℕ) : guess a 0 = a := rfl

@[simp] theorem guess_succ (a j : ℕ) : guess a (j + 1) = 2 * guess a j := rfl

theorem guess_eq_mul_pow (a j : ℕ) : guess a j = a * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [guess_succ, ih, pow_succ]; ring

theorem guess_pos {a : ℕ} (ha : 0 < a) (j : ℕ) : 0 < guess a j := by
  induction j with
  | zero => exact ha
  | succ j ih => simpa only [guess_succ] using Nat.mul_pos (by decide : 0 < 2) ih

theorem guess_monotone (a : ℕ) : Monotone (guess a) := by
  apply monotone_nat_of_le_succ
  intro j
  simp only [guess_succ]
  omega

theorem index_le_guess {a : ℕ} (ha : 0 < a) (j : ℕ) : j + 1 ≤ guess a j := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
      simp only [guess_succ]
      omega

theorem guess_reaches (a target : ℕ) (ha : 0 < a) : ∃ j, target ≤ guess a j := by
  exact ⟨target, (Nat.le_succ target).trans (index_le_guess ha target)⟩

/-- The first attempt whose guess reaches the specified target. -/
def firstAtLeast (a target : ℕ) (ha : 0 < a) : ℕ :=
  Nat.find (guess_reaches a target ha)

theorem firstAtLeast_spec (a target : ℕ) (ha : 0 < a) :
    target ≤ guess a (firstAtLeast a target ha) :=
  Nat.find_spec (guess_reaches a target ha)

theorem before_firstAtLeast {a target j : ℕ} (ha : 0 < a)
    (hj : j < firstAtLeast a target ha) : guess a j < target := by
  exact Nat.lt_of_not_ge (Nat.find_min (guess_reaches a target ha) hj)

/-- At the first qualifying attempt, the guess is strictly less than twice
the target. The assumption `a ≤ target` is essential. -/
theorem firstAtLeast_lt_twice {a target : ℕ} (ha : 0 < a) (haT : a ≤ target) :
    guess a (firstAtLeast a target ha) < 2 * target := by
  cases h : firstAtLeast a target ha with
  | zero =>
      simp only [guess_zero]
      omega
  | succ j =>
      have hj : j < firstAtLeast a target ha := by omega
      have hp := before_firstAtLeast ha hj
      simp only [guess_succ]
      omega

/-- Exact finite geometric-sum identity, without natural-number subtraction. -/
theorem sum_guesses_add_initial (a j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), guess a i) + a = 2 * guess a j := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
      rw [Finset.sum_range_succ]
      simp only [guess_succ]
      omega

theorem sum_guesses_lt_twice {a : ℕ} (ha : 0 < a) (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), guess a i) < 2 * guess a j := by
  have h := sum_guesses_add_initial a j
  omega

theorem sum_through_first_lt_four {a target : ℕ} (ha : 0 < a) (haT : a ≤ target) :
    (∑ i ∈ Finset.range (firstAtLeast a target ha + 1), guess a i) < 4 * target := by
  have hsum := sum_guesses_lt_twice ha (firstAtLeast a target ha)
  have hguess := firstAtLeast_lt_twice ha haT
  omega

/-- The actual accumulated cost through the terminating attempt, including
initialization. Attempts are numbered from zero. -/
def totalRounds (initialization : ℕ) (cost : ℕ → ℕ) (stop : ℕ) : ℕ :=
  initialization + ∑ i ∈ Finset.range (stop + 1), cost i

/-- If each attempted phase costs at most `budget * guess`, initialization
can be included at no additional multiplicative loss in the geometric sum. -/
theorem totalRounds_le_twice_last {a budget initialization stop : ℕ} {cost : ℕ → ℕ}
    (hinit : initialization ≤ budget * a)
    (hcost : ∀ i ≤ stop, cost i ≤ budget * guess a i) :
    totalRounds initialization cost stop ≤ 2 * budget * guess a stop := by
  have hsum : (∑ i ∈ Finset.range (stop + 1), cost i) ≤
      budget * (∑ i ∈ Finset.range (stop + 1), guess a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact hcost i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  unfold totalRounds
  calc
    initialization + ∑ i ∈ Finset.range (stop + 1), cost i ≤
        budget * a + budget * (∑ i ∈ Finset.range (stop + 1), guess a i) :=
      Nat.add_le_add hinit hsum
    _ = budget * ((∑ i ∈ Finset.range (stop + 1), guess a i) + a) := by ring
    _ = 2 * budget * guess a stop := by rw [sum_guesses_add_initial]; ring

/-- Deterministic bound if execution stops by the first guess at least the
target. `budget` may be chosen to be a constant times `ceil(log n)^3`. -/
theorem totalRounds_le_four_target {a target budget initialization stop : ℕ}
    {cost : ℕ → ℕ} (ha : 0 < a) (haT : a ≤ target)
    (hinit : initialization ≤ budget * a)
    (hcost : ∀ i ≤ stop, cost i ≤ budget * guess a i)
    (hstop : stop ≤ firstAtLeast a target ha) :
    totalRounds initialization cost stop ≤ 4 * budget * target := by
  have hg := guess_monotone a hstop
  have ht := firstAtLeast_lt_twice ha haT
  calc
    totalRounds initialization cost stop ≤ 2 * budget * guess a stop :=
      totalRounds_le_twice_last hinit hcost
    _ ≤ 2 * budget * guess a (firstAtLeast a target ha) := Nat.mul_le_mul_left _ hg
    _ ≤ 2 * budget * (2 * target) := Nat.mul_le_mul_left _ (Nat.le_of_lt ht)
    _ = 4 * budget * target := by ring

/-- Specialization to the deterministic BFS fallback threshold `R + k`.
This is a cost calculation; `hstop` is the operational fallback obligation. -/
theorem fallback_cost {a R k budget initialization stop : ℕ} {cost : ℕ → ℕ}
    (ha : 0 < a) (haT : a ≤ R + k)
    (hinit : initialization ≤ budget * a)
    (hcost : ∀ i ≤ stop, cost i ≤ budget * guess a i)
    (hstop : stop ≤ firstAtLeast a (R + k) ha) :
    totalRounds initialization cost stop ≤ 4 * budget * (R + k) :=
  totalRounds_le_four_target ha haT hinit hcost hstop

section Probability

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A conditional failure bound only at the first qualifying attempt is
enough. No union bound over earlier attempts, and no independence between
attempts, is required. The hypothesis `hfailure` is the unconditional form
`P(reached and failed) ≤ δ * P(reached)` of that conditional bound. -/
theorem runtime_tail_of_conditional_failure
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (stop rounds : Ω → ℕ) (j bound : ℕ) (reached failed : Set Ω) (δ : ℝ≥0∞)
    (htime : ∀ ω, stop ω ≤ j → rounds ω ≤ bound)
    (hreached : ∀ ω, j < stop ω → ω ∈ reached ∩ failed)
    (hfailure : μ (reached ∩ failed) ≤ δ * μ reached) :
    μ {ω | bound < rounds ω} ≤ δ := by
  have hsubset : {ω | bound < rounds ω} ⊆ reached ∩ failed := by
    intro ω hω
    apply hreached ω
    by_contra hn
    have hs : stop ω ≤ j := Nat.le_of_not_gt hn
    exact Nat.not_lt_of_ge (htime ω hs) hω
  calc
    μ {ω | bound < rounds ω} ≤ μ (reached ∩ failed) := measure_mono hsubset
    _ ≤ δ * μ reached := hfailure
    _ ≤ δ * 1 := mul_le_mul_left' prob_le_one δ
    _ = δ := mul_one δ

/-- Combining the checked geometric-sum bound and the checked probability
reduction gives the high-probability *outer-loop* bound under explicit
per-attempt implementation hypotheses. -/
theorem doubling_runtime_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a target budget initialization : ℕ} (ha : 0 < a) (haT : a ≤ target)
    (cost : Ω → ℕ → ℕ) (stop : Ω → ℕ)
    (reached failed : Set Ω) (δ : ℝ≥0∞)
    (hinit : initialization ≤ budget * a)
    (hcost : ∀ ω i, i ≤ stop ω → cost ω i ≤ budget * guess a i)
    (hreached : ∀ ω, firstAtLeast a target ha < stop ω → ω ∈ reached ∩ failed)
    (hfailure : μ (reached ∩ failed) ≤ δ * μ reached) :
    μ {ω | 4 * budget * target < totalRounds initialization (cost ω) (stop ω)} ≤ δ := by
  apply runtime_tail_of_conditional_failure μ stop
    (fun ω => totalRounds initialization (cost ω) (stop ω))
    (firstAtLeast a target ha) (4 * budget * target) reached failed δ
  · intro ω hstop
    exact totalRounds_le_four_target ha haT hinit (hcost ω) hstop
  · exact hreached
  · exact hfailure

end Probability

end Congest.Doubling
