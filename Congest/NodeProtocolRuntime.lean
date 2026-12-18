import Congest.NodeProtocol
import Congest.ControlProbability

/-! Geometric stopping-time bounds for the actual local-program interpreter. -/

namespace Congest.NodeProtocolRuntime

open NetworkProgram NetworkProgram.Program ControlLoop NodeProtocol Sampling
noncomputable section
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (C : Runtime.Context Id) [DecidableRel C.graph.Adj]
variable (a bfs bits exponent : ℕ) (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ C.data.n^exponent)

abbrev P := NodeProtocol.program C.data a bfs bits exponent ids hid
abbrev Core := NodeAttempt.State Id C.data.k bits

def GoodAttempts (tau : ℕ) (state : Global C.graph (Memory (Core C bits))) : Prop :=
  ∀ j, j < NodeProtocol.last C.data → tau ≤ NodeProtocol.guess C.data j →
    ∀ choices, 0 < ((loop (NodeProtocol.body C.data a bits exponent ids hid)
      NodeAttempt.success (NodeProtocol.charge C.data a bfs) j).law C.graph state).weight choices →
      ControlProbability.Common C.graph
        ((loop (NodeProtocol.body C.data a bits exponent ids hid) NodeAttempt.success
          (NodeProtocol.charge C.data a bfs) j).eval C.graph state choices) ∧
      ((∀ v, ((loop (NodeProtocol.body C.data a bits exponent ids hid) NodeAttempt.success
        (NodeProtocol.charge C.data a bfs) j).eval C.graph state choices v).halted = false) →
        (NodeProtocol.body C.data a bits exponent ids hid j).expect C.graph
          (fun v => ((loop (NodeProtocol.body C.data a bits exponent ids hid) NodeAttempt.success
            (NodeProtocol.charge C.data a bfs) j).eval C.graph state choices v).core)
          (fun result => if NodeAttempt.success (view C.graph C.source) (result C.source) then 0 else 1) ≤
            (C.data.n:ℝ)^(-((a:ℝ)+1)))

theorem runtime_tail (tau : ℕ) (htau : C.data.initial ≤ tau)
    (state : Global C.graph (Memory (Core C bits)))
    (hinitial : (state C.source).elapsed ≤ bfs*C.data.R)
    (hgood : GoodAttempts C a bfs bits exponent ids hid tau state) :
    (P C a bfs bits exponent ids hid).expect C.graph state
      (fun result => if 4*NodeProtocol.budget C.data a bfs*tau < (result C.source).elapsed then 1 else 0) ≤
        (C.data.n:ℝ)^(-((a:ℝ)+1)) := by
  let j := Doubling.firstAtLeast C.data.initial tau C.data.initial_pos
  have hi : (state C.source).elapsed ≤ NodeProtocol.budget C.data a bfs*C.data.initial :=
    hinitial.trans (NodeProtocol.initialization_bound C.data a bfs)
  have hcost : ∀ i stop, i ≤ stop → NodeProtocol.charge C.data a bfs i ≤
      NodeProtocol.budget C.data a bfs*Doubling.guess C.data.initial i := fun _ _ _ => le_rfl
  by_cases hj : j < NodeProtocol.last C.data
  · apply ControlProbability.loop_runtime_tail C.graph
      (NodeProtocol.body C.data a bits exponent ids hid) NodeAttempt.success
      (NodeProtocol.charge C.data a bfs) (NodeProtocol.last C.data+1) j
      (4*NodeProtocol.budget C.data a bfs*tau) (by omega) C.source
      ((C.data.n:ℝ)^(-((a:ℝ)+1))) (by positivity) state
    · exact Doubling.totalRounds_le_four_target C.data.initial_pos htau hi
        (fun i hi => hcost i j hi) le_rfl
    · intro choices hp
      exact hgood j hj (Doubling.firstAtLeast_spec C.data.initial tau C.data.initial_pos) choices hp
  · have hbound (choices : (P C a bfs bits exponent ids hid).Choices) :
        ((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed ≤
          4*NodeProtocol.budget C.data a bfs*tau := by
      apply (ControlLoop.loop_elapsed_le C.graph _ _ _ _ state choices C.source).trans
      exact Doubling.totalRounds_le_four_target C.data.initial_pos htau hi
        (fun i hi => hcost i (NodeProtocol.last C.data) hi) (Nat.le_of_not_gt hj)
    unfold Program.expect
    have hz : (fun choices : (P C a bfs bits exponent ids hid).Choices =>
        if 4*NodeProtocol.budget C.data a bfs*tau <
          ((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed then (1:ℝ) else 0) =
        fun _ => 0 := by
      funext choices
      simp only [not_lt.mpr (hbound choices),if_false]
    rw [hz,Distribution.expect_const]
    positivity

theorem optimal_tail (tau optimal : ℕ) (htau : C.data.initial ≤ tau)
    (comparison : ℝ) (hOPT : (tau:ℝ) ≤ comparison*(optimal:ℝ))
    (α : ℝ) (hα : α ≤ (a:ℝ)+1)
    (state : Global C.graph (Memory (Core C bits)))
    (hinitial : (state C.source).elapsed ≤ bfs*C.data.R)
    (hgood : GoodAttempts C a bfs bits exponent ids hid tau state) :
    (P C a bfs bits exponent ids hid).expect C.graph state (fun result => if
      (Asymptotics.roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (C.data.n:ℝ))^3 <
        ((result C.source).elapsed:ℝ) then 1 else 0) ≤ (C.data.n:ℝ)^(-α) := by
  have hlog : 0 ≤ Real.log (C.data.n:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ C.data.n by have := C.data.n_large; omega))
  have hb := mul_le_mul_of_nonneg_right (Asymptotics.budget_le_log_cube C a bfs) (Nat.cast_nonneg tau)
  have ho := mul_le_mul_of_nonneg_left hOPT
    (mul_nonneg (Asymptotics.roundConstant_nonneg a bfs) (pow_nonneg hlog 3))
  have hbound : (4*NodeProtocol.budget C.data a bfs*tau:ℕ) ≤
      (Asymptotics.roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (C.data.n:ℝ))^3 := by
    change ((4*C.budget a bfs*tau:ℕ):ℝ) ≤ _
    push_cast
    nlinarith
  calc
    _ ≤ (P C a bfs bits exponent ids hid).expect C.graph state
        (fun result => if 4*NodeProtocol.budget C.data a bfs*tau < (result C.source).elapsed then 1 else 0) := by
      apply Distribution.expect_mono
      intro choices
      by_cases hlate : (Asymptotics.roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (C.data.n:ℝ))^3 <
          (((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed:ℝ)
      · have hh : 4*NodeProtocol.budget C.data a bfs*tau <
            ((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed := by
          exact_mod_cast hbound.trans_lt hlate
        simp only [hlate,hh,if_true,le_refl]
      · simp only [hlate,if_false]
        split_ifs <;> norm_num
    _ ≤ (C.data.n:ℝ)^(-((a:ℝ)+1)) := runtime_tail C a bfs bits exponent ids hid tau htau state hinitial hgood
    _ ≤ (C.data.n:ℝ)^(-α) := Asymptotics.failure_exponent C.data.n_large hα

theorem worst_case (state : Global C.graph (Memory (Core C bits)))
    (hinitial : (state C.source).elapsed ≤ bfs*C.data.R)
    (choices : (P C a bfs bits exponent ids hid).Choices) :
    (((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed:ℝ) ≤
      Asymptotics.roundConstant a bfs*((C.data.R:ℝ)+C.data.k)*(Real.log (C.data.n:ℝ))^3 := by
  have hh := ControlLoop.loop_elapsed_le C.graph (NodeProtocol.body C.data a bits exponent ids hid)
    NodeAttempt.success (NodeProtocol.charge C.data a bfs) (NodeProtocol.last C.data+1) state choices C.source
  have hfull := NodeProtocol.worst_case C.data a bfs bits exponent ids hid
  rw [NodeProtocol.program_rounds] at hfull
  have hn : ((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed ≤
      4*NodeProtocol.budget C.data a bfs*(C.data.R+C.data.k) :=
    hh.trans ((Nat.add_le_add_right hinitial _).trans hfull)
  have ht : (((P C a bfs bits exponent ids hid).eval C.graph state choices C.source).elapsed:ℝ) ≤
      4*(C.budget a bfs:ℝ)*((C.data.R:ℝ)+C.data.k) := by exact_mod_cast hn
  have hb := mul_le_mul_of_nonneg_right (Asymptotics.budget_le_log_cube C a bfs)
    (show (0:ℝ) ≤ (C.data.R:ℝ)+C.data.k by positivity)
  nlinarith

end
end Congest.NodeProtocolRuntime
