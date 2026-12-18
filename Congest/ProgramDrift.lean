import Congest.ControlProbability

/-!
Multiplicative drift and the hierarchy failure bound directly for actual
local programs. Local memory need not be a finite type: each bounded program
still has a finite choice tree, and all expectations are over that tree.
-/

namespace Congest.ProgramDrift

open NetworkProgram Sampling
noncomputable section
universe u

variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {S : View Id → Type u}

theorem expectation_iterate_le (body : Program Id S S)
    (invariant : Program.Global G S → Prop) (hpreserve : body.Correct G invariant invariant)
    (N : Program.Global G S → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstep : ∀ state, invariant state → body.expect G state N ≤ ρ*N state)
    (state : Program.Global G S) (hstate : invariant state) (T : ℕ) :
    (body.iterate T).expect G state N ≤ ρ^T*N state := by
  induction T with
  | zero =>
      rw [Program.expect_deterministic G _ state state (fun _ _ => rfl)]
      simp only [pow_zero,one_mul,le_refl]
  | succ T ih =>
      rw [Program.iterate,Program.expect_seq]
      have hreplace : (body.iterate T).expect G state (fun middle => body.expect G middle N) ≤
          (body.iterate T).expect G state (fun middle => ρ*N middle) := by
        apply ControlProbability.expect_mono_positive
        intro choices hp
        exact hstep _ (Program.correct_iterate G body invariant hpreserve T state hstate choices hp)
      calc
        _ ≤ (body.iterate T).expect G state (fun middle => ρ*N middle) := hreplace
        _ = ρ*(body.iterate T).expect G state N :=
          ((body.iterate T).law G state).expect_mul ρ _
        _ ≤ ρ*(ρ^T*N state) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ^(T+1)*N state := by ring

theorem failure_bound (body : Program Id S S)
    (invariant : Program.Global G S → Prop) (hpreserve : body.Correct G invariant invariant)
    (N : Program.Global G S → ℕ)
    (hstep : ∀ state, invariant state →
      body.expect G state (fun result => (N result:ℝ)) ≤ (31/32)*(N state:ℝ))
    (state : Program.Global G S) (hstate : invariant state)
    (n α : ℝ) (T : ℕ) (hn : 0 < n) (hinit : (N state:ℝ) ≤ n)
    (hsteps : 32*(α+2)*Real.log n ≤ (T:ℝ)) :
    (body.iterate T).expect G state (fun result => if 0 < N result then 1 else 0) ≤ n^(-(α+1)) := by
  calc
    _ ≤ (body.iterate T).expect G state (fun result => (N result:ℝ)) :=
      ((body.iterate T).law G state).probability_positive_le_expect _
    _ ≤ (31/32:ℝ)^T*(N state:ℝ) :=
      expectation_iterate_le G body invariant hpreserve (fun result => (N result:ℝ))
        (31/32) (by norm_num) hstep state hstate T
    _ ≤ (31/32:ℝ)^T*n := mul_le_mul_of_nonneg_left hinit (pow_nonneg (by norm_num) T)
    _ ≤ Real.exp (-(T:ℝ)/32)*n :=
      mul_le_mul_of_nonneg_right (Distribution.contraction_power_le_exp T) hn.le
    _ = Real.exp (Real.log n-(T:ℝ)/32) := by
      nth_rw 1 [← Real.exp_log hn]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log n*(-(α+1))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = n^(-(α+1)) := (Real.rpow_def_of_pos hn _).symm

end
end Congest.ProgramDrift
