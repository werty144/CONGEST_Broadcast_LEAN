import Congest.StateTransport
import Congest.ProbabilityRestriction

/-! Restriction and mixing identities for complete finite Markov histories. -/

namespace Congest.MarkovRestriction

open Sampling LocalRandomness IndependentTrajectories
noncomputable section

variable {I J S : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]

theorem mixture_expect (μ : Distribution S) (K : ℕ → S → Distribution S)
    (T : ℕ) (f : (Fin (T+1) → S) → ℝ) :
    μ.expect (fun initial => ((Distribution.pure initial).trajectories K T).expect f) =
      (μ.trajectories K T).expect f := by
  induction T with
  | zero => simp only [Distribution.trajectories,Distribution.expect_map,Distribution.expect_pure]
  | succ T ih =>
      simp only [Distribution.trajectories,Distribution.expect_bind,Distribution.expect_map]
      exact ih (fun history => (K T (history (Fin.last T))).expect (fun next => f (Fin.snoc history next)))

theorem trajectories_mixture (μ : Distribution S) (K : ℕ → S → Distribution S) (T : ℕ) :
    μ.bind (fun initial => (Distribution.pure initial).trajectories K T) = μ.trajectories K T := by
  apply distribution_eq_of_expect
  intro f
  rw [Distribution.expect_bind]
  exact mixture_expect μ K T f

theorem positive_bind {A B : Type*} [Fintype A] [Fintype B]
    (μ : Distribution A) (K : A → Distribution B) (a : A) (b : B)
    (ha : 0 < μ.weight a) (hb : 0 < (K a).weight b) :
    0 < (μ.bind K).weight b := by
  have hterm : μ.weight a * (K a).weight b ≤ (μ.bind K).weight b :=
    Finset.single_le_sum (fun x _ => mul_nonneg (μ.nonneg x) ((K x).nonneg b)) (Finset.mem_univ a)
  exact (mul_pos ha hb).trans_le hterm

theorem positive_mixture (μ : Distribution S) (K : ℕ → S → Distribution S) (T : ℕ)
    (initial : S) (history : Fin (T+1) → S)
    (hi : 0 < μ.weight initial)
    (hh : 0 < ((Distribution.pure initial).trajectories K T).weight history) :
    0 < (μ.trajectories K T).weight history := by
  rw [← trajectories_mixture]
  exact positive_bind μ (fun initial => (Distribution.pure initial).trajectories K T) initial history hi hh

def restrict (embed : I → J) (state : J → S) : I → S := fun i => state (embed i)
def restrictHistory (embed : I → J) (T : ℕ) (history : Fin (T+1) → J → S) :
    Fin (T+1) → I → S := fun t => restrict embed (history t)

theorem joint_kernel_restrict (embed : I → J) (hinj : Function.Injective embed)
    (K : ℕ → S → Distribution S) (t : ℕ) (state : J → S) :
    (jointKernel (fun (_ : J) => K) t state).map (restrict embed) =
      jointKernel (fun (_ : I) => K) t (restrict embed state) :=
  ProbabilityRestriction.independent_restrict (fun j => K t (state j)) embed hinj

theorem trajectories_restrict (embed : I → J) (hinj : Function.Injective embed)
    (μ : Distribution (J → S)) (K : ℕ → S → Distribution S) (T : ℕ) :
    (μ.trajectories (jointKernel (fun (_ : J) => K)) T).map (restrictHistory embed T) =
      (μ.map (restrict embed)).trajectories (jointKernel (fun (_ : I) => K)) T :=
  StateTransport.Distribution.trajectories_map μ _ _ _ (joint_kernel_restrict embed hinj K) T

theorem pure_trajectories_restrict (embed : I → J) (hinj : Function.Injective embed)
    (initial : J → S) (K : ℕ → S → Distribution S) (T : ℕ) :
    ((Distribution.pure initial).trajectories (jointKernel (fun (_ : J) => K)) T).map
      (restrictHistory embed T) =
      (Distribution.pure (restrict embed initial)).trajectories (jointKernel (fun (_ : I) => K)) T := by
  rw [trajectories_restrict embed hinj,StateTransport.Distribution.map_pure]

end
end Congest.MarkovRestriction
