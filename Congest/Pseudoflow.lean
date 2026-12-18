import Congest.MirrorProx

/-!
# Analytic guarantee of the pseudoflow optimizer

This module assembles the actual regularizer, mirror-prox analysis, integral
path comparator, and final rounding. A `Run` is a sequence of the actual
perturbed proximal minimizers. It is a proof-bearing trace, not an axiom.
-/

namespace Congest.Pseudoflow

open Finset Real Set
open CongestBroadcast.Optimization
open Congest.MirrorProx
open Congest.Comparator

noncomputable section

/-- The paper's iteration count is more than sufficient for the comparator
cost, including its additive constant. -/
theorem iteration_budget
    {n H X N : ℝ} (hn : 2 ≤ n) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hN : 131072 * H * log n ≤ N) :
    (2505 * (H + 1) * X * log n + 1 / 32) / N ≤ X / 16 := by
  have hlog := log_n_ge_two_thirds hn
  have hlogpos : 0 < log n := by linarith
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := by linarith
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hmass1 : log n ≤ X * log n := by nlinarith
  have hmass2 : X * log n ≤ H * X * log n := by
    have h := mul_le_mul_of_nonneg_right hH (show 0 ≤ X * log n by positivity)
    nlinarith
  have hproduct : (2 / 3 : ℝ) ≤ H * X * log n := hlog.trans (hmass1.trans hmass2)
  have hHbound := mul_le_mul_of_nonneg_right (show H + 1 ≤ 2 * H by linarith)
    (show 0 ≤ X * log n by positivity)
  have hNbound := mul_le_mul_of_nonneg_right hN (show 0 ≤ X / 16 by positivity)
  apply (div_le_iff₀ hNpos).2
  nlinarith

variable {V J : Type*} [Fintype V] [Fintype J]

/-- A feasible accurate mirror-prox execution. Every minimum is for the
concrete objective, domain, and regularizer. -/
structure Run (ν n : ℝ) (A : V → J → ℝ) (c U : J → ℝ) (N : ℕ) where
  w : ℕ → State J V
  z : ℕ → State J V
  e : ℕ → State J V
  e' : ℕ → State J V
  feasible_w : ∀ t ≤ N, w t ∈ box ν U
  feasible_z : ∀ t < N, z t ∈ box ν U
  initial : w 0 = pack (fun _j => ν) (fun _v => 0)
  error_e : ∀ t < N, AccurateError n (e t)
  error_e' : ∀ t < N, AccurateError n (e' t)
  first : ∀ t < N, IsMinOn
    (fun v => dot (gameGradient A c (w t) + e t) v + bregman (phi ν A) (gradient ν A) (w t) v)
    (box ν U) (z t)
  second : ∀ t < N, IsMinOn
    (fun v => dot (gameGradient A c (z t) + e' t) v + bregman (phi ν A) (gradient ν A) (w t) v)
    (box ν U) (w (t + 1))

/-- The average of the half-iterates. -/
def Run.average {ν n : ℝ} {A : V → J → ℝ} {c U : J → ℝ} {N : ℕ}
    (run : Run ν n A c U N) : State J V := mean N run.z

theorem Run.average_feasible {ν n : ℝ} {A : V → J → ℝ} {c U : J → ℝ} {N : ℕ}
    (run : Run ν n A c U N) (hN : 0 < N) : run.average ∈ box ν U :=
  mean_box N hN run.z run.feasible_z

theorem Run.game_gap
    {ν n : ℝ} (hν : 0 < ν) (hn : 0 < n)
    {A : V → J → ℝ} {c U : J → ℝ} {N : ℕ}
    (hU : (∑ j, U j) ≤ 4 * n ^ 3) (hV : (Fintype.card V : ℝ) ≤ n)
    (run : Run ν n A c U N) (hN : 0 < N)
    (u : State J V) (hu : u ∈ box ν U) :
    game A c (primal run.average) (dual u) - game A c (primal u) (dual run.average) ≤
      phi ν A u / N + 1 / 50 := by
  exact mirror_prox_game_gap hν hn A c U hU hV N hN run.w run.z run.e run.e'
    run.feasible_w run.feasible_z run.initial run.error_e run.error_e' run.first run.second u hu

/-- Cardinality and per-coordinate capacities imply the mass bound used by C.5. -/
theorem total_capacity_bound {n : ℝ} (hn : 2 ≤ n) (U : J → ℝ)
    (hU : ∀ j, U j ≤ 4 * n) (hcard : (Fintype.card J : ℝ) ≤ n ^ 2) :
    (∑ j, U j) ≤ 4 * n ^ 3 := by
  calc
    (∑ j, U j) ≤ ∑ _j : J, 4 * n := Finset.sum_le_sum (fun j _hj => hU j)
    _ = (Fintype.card J : ℝ) * (4 * n) := by simp
    _ ≤ n ^ 2 * (4 * n) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * n ^ 3 := by ring

/-- The actual average-iterate objective guarantee in the proof of A.2.
The only algorithmic hypothesis is a `Run` of accurate proximal steps. -/
theorem average_objective_bound
    {n H X : ℝ} (hn : 2 ≤ n) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (A : V → J → ℝ) (c U : J → ℝ)
    (hUlow : ∀ j, 1 ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * n)
    (hcolumn : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hcost : ∀ j, |c j| ≤ 1)
    (hJ : (Fintype.card J : ℝ) ≤ n ^ 2) (hV : (Fintype.card V : ℝ) ≤ n)
    (N : ℕ) (hN : 0 < N) (hiterations : 131072 * H * log n ≤ (N : ℝ))
    (run : Run (nu n) n A c U N)
    (xstar : J → ℕ) (hstar : ∀ j, (xstar j : ℝ) ≤ U j)
    (hmass : (∑ j, (xstar j : ℝ)) ≤ (H + 1) * X) :
    objective A c (primal run.average) - objective A c (fun j => (xstar j : ℝ)) ≤
      X / 16 + 1 / 25 := by
  let y' : V → ℝ := fun v => signPotential (matVec A (primal run.average) v)
  let u : State J V := pack (floored (nu n) xstar) y'
  have hy' : ∀ v, |y' v| ≤ 1 := fun v => abs_le.mpr (signPotential_mem _)
  have hu : u ∈ box (nu n) U :=
    ⟨floored_feasible hn U xstar hUlow hstar, hy'⟩
  have hnpos : 0 < n := by linarith
  have htotal := total_capacity_bound hn U hUhigh hJ
  have hgap := run.game_gap (nu_pos hn) hnpos htotal hV hN u hu
  have hphi := floored_comparator_regularizer hn A xstar y'
    (fun j => (hstar j).trans (hUhigh j)) hy' hcolumn hJ
  have hlog := log_n_ge_two_thirds hn
  have hmass' := mul_le_mul_of_nonneg_right hmass (show 0 ≤ 2505 * log n by positivity)
  have hbound : phi (nu n) A u ≤ 2505 * (H + 1) * X * log n + 1 / 32 := by
    change Regularizer.regularizer (nu n) A (floored (nu n) xstar) y' ≤ _
    nlinarith
  have hdivide := div_le_div_of_nonneg_right hbound (show (0 : ℝ) ≤ N by positivity)
  have hbudget := iteration_budget hn hH hX hiterations
  have hgap' : game A c (primal run.average) y' -
      game A c (floored (nu n) xstar) (dual run.average) ≤ X / 16 + 1 / 50 := by
    change game A c (primal run.average) y' -
      game A c (floored (nu n) xstar) (dual run.average) ≤ _ at hgap
    linarith
  have havg := run.average_feasible hN
  have hobj := objective_gap_of_game_gap A c (primal run.average) (floored (nu n) xstar)
    (dual run.average) (X / 16 + 1 / 50) (fun v => abs_le.mp (havg.2 v)) hgap'
  have hfloor := floored_comparator_objective hn A c xstar hcolumn hcost hJ
  linarith

/-- The final output grid width in A.2. -/
def delta (n : ℝ) : ℝ := 1 / (1024 * n ^ 4)

def rounded (n : ℝ) (x : J → ℝ) (j : J) : ℝ := delta n * (⌊x j / delta n⌋ : ℝ)

theorem delta_pos {n : ℝ} (hn : 2 ≤ n) : 0 < delta n := by unfold delta; positivity

theorem delta_eq_nu_div (n : ℝ) : delta n = nu n / 16 := by
  unfold delta nu
  ring

theorem output_rounding_budget
    {n : ℝ} (hn : 2 ≤ n) (hJ : (Fintype.card J : ℝ) ≤ n ^ 2) :
    3 * (Fintype.card J : ℝ) * delta n ≤ 3 / 4096 := by
  rw [delta_eq_nu_div]
  have h := floor_objective_budget hn hJ
  linarith

/-- The rounded output stays in the original feasible box, whose lower bound
is zero rather than the artificial positive floor. -/
theorem rounded_feasible
    {n : ℝ} (hn : 2 ≤ n) {A : V → J → ℝ} {c U : J → ℝ} {N : ℕ}
    (run : Run (nu n) n A c U N) (hN : 0 < N) :
    ∀ j, 0 ≤ rounded n (primal run.average) j ∧ rounded n (primal run.average) j ≤ U j := by
  intro j
  have havg := run.average_feasible hN
  have hxpos := primal_pos_of_box (nu_pos hn) havg j
  have hround := round_down_properties (primal run.average j) (delta n) hxpos.le (delta_pos hn)
  exact ⟨hround.1, hround.2.1.trans (havg.1 j).2⟩

/-- The negative objective guarantee of A.2, with the comparator and final
rounding both included. This theorem uses no own-paper optimization axiom. -/
theorem local_pseudoflow_bound
    {n H X : ℝ} (hn : 2 ≤ n) (hH : 1 ≤ H) (hX : 1 ≤ X)
    (A : V → J → ℝ) (c U : J → ℝ)
    (hUlow : ∀ j, 1 ≤ U j) (hUhigh : ∀ j, U j ≤ 4 * n)
    (hcolumn : ∀ j, (∑ v, |A v j|) ≤ 2)
    (hcost : ∀ j, |c j| ≤ 1)
    (hJ : (Fintype.card J : ℝ) ≤ n ^ 2) (hV : (Fintype.card V : ℝ) ≤ n)
    (N : ℕ) (hN : 0 < N) (hiterations : 131072 * H * log n ≤ (N : ℝ))
    (run : Run (nu n) n A c U N)
    (xstar : J → ℕ) (hstar : ∀ j, (xstar j : ℝ) ≤ U j)
    (hmass : (∑ j, (xstar j : ℝ)) ≤ (H + 1) * X)
    (hcomparator : objective A c (fun j => (xstar j : ℝ)) ≤ -(3 * X / 8)) :
    objective A c (rounded n (primal run.average)) ≤ -X / 4 := by
  have haverage := average_objective_bound hn hH hX A c U hUlow hUhigh hcolumn hcost hJ hV
    N hN hiterations run xstar hstar hmass
  have havg := run.average_feasible hN
  have hcoord : ∀ j, |rounded n (primal run.average) j - primal run.average j| ≤ delta n := by
    intro j
    exact (round_down_properties _ _ (primal_pos_of_box (nu_pos hn) havg j).le (delta_pos hn)).2.2.le
  have hround := objective_rounding_bound A c (rounded n (primal run.average)) (primal run.average)
    (delta n) hcolumn hcost hcoord
  have hroundbudget := output_rounding_budget hn hJ
  exact local_pseudoflow_objective X (objective A c (fun j => (xstar j : ℝ)))
    (objective A c (primal run.average)) (objective A c (rounded n (primal run.average)))
    hX hcomparator haverage (hround.trans hroundbudget)

end
end Congest.Pseudoflow
