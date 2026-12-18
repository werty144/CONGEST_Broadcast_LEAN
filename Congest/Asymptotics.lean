import Congest.Runtime

/-!
Explicit natural-log round bounds and arbitrary real failure exponents for
the constructed stopping rule. The comparison with OPT is isolated as the
one numerical premise supplied by the cited broadcast lower bound.
-/

namespace Congest.Asymptotics

open Sampling Runtime
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

def roundConstant (a bfs : ℕ) : ℝ := 463856467968*((bfs:ℝ)+1)*((a:ℝ)+2)

theorem roundConstant_nonneg (a bfs : ℕ) : 0 ≤ roundConstant a bfs := by
  unfold roundConstant
  positivity

theorem budget_le_log_cube (C : Context V) (a bfs : ℕ) :
    4*(C.budget a bfs:ℝ) ≤ roundConstant a bfs*(Real.log (C.data.n:ℝ))^3 := by
  have hh := Parameters.budget_le_log_cube (a := a) C.data.n_large
  have hf : (0:ℝ) ≤ (bfs:ℝ)+1 := by positivity
  have hm := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 4*((bfs:ℝ)+1) by positivity)
  unfold Context.budget roundConstant
  push_cast
  nlinarith

theorem worst_case (C : Context V) (a bfs : ℕ) (ω : C.Outcome a) :
    (C.rounds a bfs ω:ℝ) ≤
      roundConstant a bfs*((C.data.R:ℝ)+C.data.k)*(Real.log (C.data.n:ℝ))^3 := by
  have ht : (C.rounds a bfs ω:ℝ) ≤ 4*(C.budget a bfs:ℝ)*((C.data.R:ℝ)+C.data.k) := by
    exact_mod_cast C.worst_case a bfs ω
  have hb := mul_le_mul_of_nonneg_right (budget_le_log_cube C a bfs)
    (show (0:ℝ) ≤ (C.data.R:ℝ)+C.data.k by positivity)
  nlinarith

theorem worst_case_diameter (C : Context V) (a bfs diameter : ℕ)
    (hR : C.data.R ≤ diameter) (ω : C.Outcome a) :
    (C.rounds a bfs ω:ℝ) ≤
      roundConstant a bfs*((diameter:ℝ)+C.data.k)*(Real.log (C.data.n:ℝ))^3 := by
  have hh := worst_case C a bfs ω
  have hlog : 0 ≤ Real.log (C.data.n:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ C.data.n by have := C.data.n_large; omega))
  have hRR : (C.data.R:ℝ) ≤ diameter := by exact_mod_cast hR
  have hm := mul_le_mul_of_nonneg_left hRR
    (mul_nonneg (roundConstant_nonneg a bfs) (pow_nonneg hlog 3))
  nlinarith

theorem failure_exponent {n a : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : α ≤ (a:ℝ)+1) :
    (n:ℝ)^(-((a:ℝ)+1)) ≤ (n:ℝ)^(-α) := by
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1 ≤ n by omega)
  · linarith

/-- The high-probability bound in the main theorem's OPT/log^3 form. `hOPT`
is exactly the comparison delegated to related work; the stopping-time and
hierarchy estimates have been proved for the concrete algorithm. -/
theorem optimal_runtime_tail (C : Context V) (a bfs tau optimal : ℕ)
    (htau : C.data.initial ≤ tau) (hpacking : C.PackingAbove tau)
    (comparison : ℝ) (hcomparison : 0 ≤ comparison)
    (hOPT : (tau:ℝ) ≤ comparison*(optimal:ℝ)) (α : ℝ) (hα : α ≤ (a:ℝ)+1) :
    (C.law a).expect (fun ω => if
      (roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (C.data.n:ℝ))^3 <
        (C.rounds a bfs ω:ℝ) then 1 else 0) ≤ (C.data.n:ℝ)^(-α) := by
  have hlog : 0 ≤ Real.log (C.data.n:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ C.data.n by have := C.data.n_large; omega))
  have hb := mul_le_mul_of_nonneg_right (budget_le_log_cube C a bfs)
    (Nat.cast_nonneg tau)
  have ho := mul_le_mul_of_nonneg_left hOPT
    (mul_nonneg (roundConstant_nonneg a bfs) (pow_nonneg hlog 3))
  have hbound : (4*C.budget a bfs*tau:ℕ) ≤
      (roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (C.data.n:ℝ))^3 := by
    push_cast
    nlinarith
  calc
    _ ≤ (C.law a).expect (fun ω => if 4*C.budget a bfs*tau < C.rounds a bfs ω then 1 else 0) := by
      apply Distribution.expect_mono
      intro ω
      by_cases hh : (roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (C.data.n:ℝ))^3 <
          (C.rounds a bfs ω:ℝ)
      · have hlate : 4*C.budget a bfs*tau < C.rounds a bfs ω := by
          have hreal := hbound.trans_lt hh
          exact_mod_cast hreal
        simp [hh,hlate]
      · simp only [hh,if_false]
        split_ifs <;> norm_num
    _ ≤ (C.data.n:ℝ)^(-((a:ℝ)+1)) := C.runtime_tail a bfs tau htau hpacking
    _ ≤ (C.data.n:ℝ)^(-α) := failure_exponent C.data.n_large hα

theorem failure_parameter_exists (α : ℝ) : ∃ a : ℕ, α ≤ (a:ℝ)+1 := by
  refine ⟨⌈α⌉₊, ?_⟩
  have h := Nat.le_ceil α
  linarith

end
end Congest.Asymptotics
