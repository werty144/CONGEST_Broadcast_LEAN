import Congest.Doubling
import Congest.Sampling

/-!
An actual finite outer-loop stopping rule: attempts use fresh independent
randomness, and the last attempt is an unconditional deterministic fallback.
The success laws are inputs to this generic control-flow module. Their
instantiation by the hierarchy kernel is a separate theorem.
-/

namespace Congest.FiniteDoubling

open Sampling Distribution Doubling
noncomputable section

def successAt {last : ℕ} (outcome : Fin last → Bool) (j : ℕ) : Bool :=
  if h : j < last then outcome ⟨j,h⟩ else true

theorem success_fallback {last : ℕ} (outcome : Fin last → Bool) :
    successAt outcome last = true := by simp [successAt]

def stop {last : ℕ} (outcome : Fin last → Bool) : ℕ :=
  Nat.find (show ∃ j, successAt outcome j = true from ⟨last,success_fallback outcome⟩)

theorem stop_success {last : ℕ} (outcome : Fin last → Bool) :
    successAt outcome (stop outcome) = true := by
  unfold stop
  exact Nat.find_spec (show ∃ j, successAt outcome j = true from ⟨last,success_fallback outcome⟩)

theorem stop_le_fallback {last : ℕ} (outcome : Fin last → Bool) : stop outcome ≤ last :=
  Nat.find_min' _ (success_fallback outcome)

theorem stop_le_of_success {last j : ℕ} (outcome : Fin last → Bool)
    (hs : successAt outcome j = true) : stop outcome ≤ j := Nat.find_min' _ hs

theorem coordinate_false_of_late {last j : ℕ} (outcome : Fin last → Bool)
    (hj : j < last) (hlate : j < stop outcome) : outcome ⟨j,hj⟩ = false := by
  have h : successAt outcome j ≠ true := Nat.find_min _ hlate
  simpa [successAt,hj] using h

def law (last : ℕ) (attempt : Fin last → Distribution Bool) : Distribution (Fin last → Bool) :=
  Distribution.independent attempt

theorem late_probability {last j : ℕ} (attempt : Fin last → Distribution Bool)
    (hj : j < last) :
    (law last attempt).expect (fun ω => if j < stop ω then 1 else 0) ≤
      (attempt ⟨j,hj⟩).expect (fun b => if b then 0 else 1) := by
  calc
    _ ≤ (law last attempt).expect (fun ω => if ω ⟨j,hj⟩ then 0 else 1) := by
      apply Distribution.expect_mono
      intro ω
      by_cases hh : j < stop ω
      · simp [hh,coordinate_false_of_late ω hj hh]
      · simp only [hh,if_false]
        cases ω ⟨j,hj⟩ <;> norm_num
    _ = _ := Distribution.expect_independent_coordinate attempt ⟨j,hj⟩ (fun b => if b then 0 else 1)

theorem late_probability_or_fallback {last j : ℕ} (attempt : Fin last → Distribution Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hfail : ∀ hj : j < last, (attempt ⟨j,hj⟩).expect (fun b => if b then 0 else 1) ≤ δ) :
    (law last attempt).expect (fun ω => if j < stop ω then 1 else 0) ≤ δ := by
  by_cases hj : j < last
  · exact (late_probability attempt hj).trans (hfail hj)
  · have heq : (fun ω : Fin last → Bool => if j < stop ω then (1:ℝ) else 0) = fun _ => 0 := by
      funext ω
      have hs := stop_le_fallback ω
      simp [show ¬j < stop ω by omega]
    rw [heq,Distribution.expect_const]
    exact hδ

/-- Each attempt is charged its fixed round budget. -/
def rounds {last : ℕ} (initial a budget : ℕ) (outcome : Fin last → Bool) : ℕ :=
  totalRounds initial (fun j => budget*guess a j) (stop outcome)

theorem rounds_le_last {last initial a budget : ℕ} (outcome : Fin last → Bool)
    (hinit : initial ≤ budget*a) :
    rounds initial a budget outcome ≤ 2*budget*guess a last := by
  have hh := totalRounds_le_twice_last (stop := stop outcome) hinit (fun _ _ => le_rfl)
  have hm := guess_monotone a (stop_le_fallback outcome)
  exact hh.trans (Nat.mul_le_mul_left _ hm)

theorem worst_case {a target initial budget : ℕ} (ha : 0 < a) (hat : a ≤ target)
    (outcome : Fin (firstAtLeast a target ha) → Bool) (hinit : initial ≤ budget*a) :
    rounds initial a budget outcome ≤ 4*budget*target :=
  totalRounds_le_four_target ha hat hinit (fun _ _ => le_rfl) (stop_le_fallback outcome)

/-- The high-probability geometric-sum bound for the defined stopping rule.
No assumption about earlier guesses is needed. -/
theorem runtime_tail {last a target initial budget : ℕ} (ha : 0 < a) (hat : a ≤ target)
    (attempt : Fin last → Distribution Bool) (δ : ℝ) (hδ : 0 ≤ δ)
    (hinit : initial ≤ budget*a)
    (hfail : ∀ hj : firstAtLeast a target ha < last,
      (attempt ⟨firstAtLeast a target ha,hj⟩).expect (fun b => if b then 0 else 1) ≤ δ) :
    (law last attempt).expect (fun ω =>
      if 4*budget*target < rounds initial a budget ω then 1 else 0) ≤ δ := by
  calc
    _ ≤ (law last attempt).expect (fun ω => if firstAtLeast a target ha < stop ω then 1 else 0) := by
      apply Distribution.expect_mono
      intro ω
      by_cases hlate : 4*budget*target < rounds initial a budget ω
      · have hs : firstAtLeast a target ha < stop ω := by
          by_contra hh
          have hbound := totalRounds_le_four_target ha hat hinit
            (fun _ _ => (le_refl _ : budget*guess a _ ≤ budget*guess a _))
            (Nat.le_of_not_gt hh)
          exact Nat.not_lt_of_ge hbound hlate
        simp [hlate,hs]
      · simp only [hlate,if_false]
        split_ifs <;> norm_num
    _ ≤ δ := late_probability_or_fallback attempt δ hδ hfail

end
end Congest.FiniteDoubling
