import Congest.LocalRandomness

/-!
# Per-token trajectories and per-round independent updates agree

This is the exact finite-product interchange connecting local random
destination updates to the independent labelled trajectories analyzed in
the hierarchy probability kernel.
-/

namespace Congest.IndependentTrajectories

open Sampling LocalRandomness

noncomputable section
attribute [local instance] Classical.propDecidable

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

def transpose (T : ℕ) (trace : I → Fin (T + 1) → Ω) : Fin (T + 1) → I → Ω :=
  fun t i => trace i t

def jointKernel (K : I → ℕ → Ω → Distribution Ω) (t : ℕ) (state : I → Ω) :
    Distribution (I → Ω) := Distribution.independent (fun i => K i t (state i))

theorem transpose_snoc (T : ℕ) (past : I → Fin (T + 1) → Ω) (next : I → Ω) :
    transpose (T + 1) (fun i => Fin.snoc (past i) (next i)) =
      Fin.snoc (transpose T past) next := by
  funext t i
  refine Fin.lastCases ?_ (fun j => ?_) t
  · simp [transpose]
  · simp [transpose]

theorem transpose_constant (state : I → Ω) :
    transpose 0 (fun i (_ : Fin 1) => state i) = fun (_ : Fin 1) => state := rfl

theorem trajectory_expect (μ : I → Distribution Ω) (K : I → ℕ → Ω → Distribution Ω)
    (T : ℕ) (f : (Fin (T + 1) → I → Ω) → ℝ) :
    (Distribution.independent (fun i => (μ i).trajectories (K i) T)).expect
      (fun trace => f (transpose T trace)) =
      ((Distribution.independent μ).trajectories (jointKernel K) T).expect f := by
  induction T with
  | zero =>
      have heq := independent_map μ (fun _ (x : Ω) (_ : Fin 1) => x)
      simp only [Distribution.trajectories]
      rw [← heq, Distribution.expect_map, Distribution.expect_map]
      rfl
  | succ T ih =>
      let prefixLaw := Distribution.independent (fun i => (μ i).trajectories (K i) T)
      let nextLaw (past : I → Fin (T + 1) → Ω) :=
        Distribution.independent (fun i => K i T (past i (Fin.last T)))
      have hstep : Distribution.independent (fun i => (μ i).trajectories (K i) (T + 1)) =
          prefixLaw.bind (fun past =>
            (nextLaw past).map (fun next i => Fin.snoc (past i) (next i))) := by
        have hb := independent_bind (A := Fin (T + 1) → Ω) (B := Fin (T + 1 + 1) → Ω)
          (fun i => (μ i).trajectories (K i) T)
          (fun (i : I) (past : Fin (T + 1) → Ω) =>
            (K i T (past (Fin.last T))).map (fun (next : Ω) => Fin.snoc past next))
        simp only [Distribution.trajectories]
        rw [← hb]
        congr 1
        funext past
        exact (independent_map (B := Fin (T + 1 + 1) → Ω)
          (fun i => K i T (past i (Fin.last T)))
          (fun i next => Fin.snoc (past i) next)).symm
      rw [hstep, Distribution.expect_bind]
      have hnext (past : I → Fin (T + 1) → Ω) :
          ((nextLaw past).map (fun next i => Fin.snoc (past i) (next i))).expect
            (fun trace => f (transpose (T + 1) trace)) =
          (jointKernel K T (transpose T past (Fin.last T))).expect
            (fun next => f (Fin.snoc (transpose T past) next)) := by
        rw [Distribution.expect_map]
        simp only [transpose_snoc]
        rfl
      simp_rw [hnext]
      have h := ih (fun past => (jointKernel K T (past (Fin.last T))).expect
        (fun next => f (Fin.snoc past next)))
      simpa only [Distribution.trajectories, Distribution.expect_bind, Distribution.expect_map]
        using h

/-- Equality of the full history law after transposing token and time
indices. The claim includes every success, overflow, and predecessor event. -/
theorem trajectory_law (μ : I → Distribution Ω) (K : I → ℕ → Ω → Distribution Ω) (T : ℕ) :
    (Distribution.independent (fun i => (μ i).trajectories (K i) T)).map (transpose T) =
      (Distribution.independent μ).trajectories (jointKernel K) T := by
  apply distribution_eq_of_expect
  intro f
  rw [Distribution.expect_map]
  exact trajectory_expect μ K T f

end
end Congest.IndependentTrajectories
