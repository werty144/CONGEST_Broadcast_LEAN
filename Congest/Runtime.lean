import Congest.RunParameters
import Congest.RecordedHierarchy
import Congest.DependentProduct
import Congest.FiniteDoubling

/-!
The complete finite randomness space and stopping rule for all guesses.
Every non-fallback attempt contains its actual coloring and token histories.
The runtime estimate assumes only the short-path packing premise at guesses
at least the external cut parameter. Network realization and packet delivery
are proved in the separate protocol and delivery modules.
-/

namespace Congest.Runtime

open Sampling Doubling
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Context (V : Type*) [Fintype V] where
  data : RunParameters.Data
  graph : SimpleGraph V
  source : V
  size_eq : Fintype.card V = data.n
  neighbors : ∀ v : V, ∃ u, graph.Adj v u

namespace Context

variable (C : Context V)

def guess (j : ℕ) : ℕ := Doubling.guess C.data.initial j

theorem initial_le_guess (j : ℕ) : C.data.initial ≤ C.guess j := by
  exact Doubling.guess_monotone C.data.initial (Nat.zero_le j)

def hierarchy (j : ℕ) : HierarchyKernel.Setup V :=
  C.data.setup C.graph C.source C.size_eq C.neighbors (C.guess j) (C.initial_le_guess j)

def last : ℕ := firstAtLeast C.data.initial C.data.fallback C.data.initial_pos

def phaseCount (a : ℕ) : ℕ := Parameters.phases a C.data.n

abbrev Outcome (a : ℕ) := ∀ j : Fin C.last, RecordedHierarchy.History (C.hierarchy j.val) (C.phaseCount a)

def attemptLaw (a j : ℕ) := RecordedHierarchy.law (C.hierarchy j) (C.phaseCount a)

def law (a : ℕ) : Distribution (C.Outcome a) :=
  DependentProduct.law (fun j : Fin C.last => C.attemptLaw a j.val)

def success (a : ℕ) (ω : C.Outcome a) (j : Fin C.last) : Bool :=
  decide ((RecordedHierarchy.current (C.hierarchy j.val)
    (ω j (Fin.last (C.phaseCount a)))).val = {C.source})

def stop (a : ℕ) (ω : C.Outcome a) : ℕ := FiniteDoubling.stop (C.success a ω)

def budget (a bfs : ℕ) : ℕ := (bfs+1)*Parameters.budget a C.data.n
def initialization (bfs : ℕ) : ℕ := bfs*C.data.R

def rounds (a bfs : ℕ) (ω : C.Outcome a) : ℕ :=
  FiniteDoubling.rounds (C.initialization bfs) C.data.initial (C.budget a bfs) (C.success a ω)

theorem initialization_bound (a bfs : ℕ) :
    C.initialization bfs ≤ C.budget a bfs*C.data.initial := by
  have hc := Parameters.logSize_pos C.data.n_large
  have hb : 1 ≤ Parameters.budget a C.data.n := by
    change 0 < Parameters.budget a C.data.n
    unfold Parameters.budget
    positivity
  have hf : bfs ≤ C.budget a bfs := by unfold budget; nlinarith
  exact Nat.mul_le_mul hf (le_max_left _ _)

theorem stop_le_fallback (a : ℕ) (ω : C.Outcome a) : C.stop a ω ≤ C.last :=
  FiniteDoubling.stop_le_fallback _

theorem worst_case (a bfs : ℕ) (ω : C.Outcome a) :
    C.rounds a bfs ω ≤ 4*C.budget a bfs*(C.data.R+C.data.k) := by
  exact FiniteDoubling.worst_case C.data.initial_pos C.data.initial_le_fallback.le
    (C.success a ω) (C.initialization_bound a bfs)

/-- The only structural premise needed for the randomized estimate. -/
def PackingAbove (tau : ℕ) : Prop :=
  ∀ j, tau ≤ C.guess j → ∀ W, (C.hierarchy j).HasPacking W

theorem failure_at (a : ℕ) (j : Fin C.last)
    (hpacking : ∀ W, (C.hierarchy j.val).HasPacking W) :
    (C.law a).expect (fun ω => if C.success a ω j then 0 else 1) ≤
      (C.data.n:ℝ)^(-((a:ℝ)+1)) := by
  have hsteps : 32*((a:ℝ)+2)*Real.log (Fintype.card V:ℝ) ≤ (C.phaseCount a:ℝ) := by
    rw [C.size_eq]
    exact Parameters.phases_ge_log (by have := C.data.n_large; omega)
  have h := RecordedHierarchy.failure_probability (C.hierarchy j.val) hpacking (a:ℝ)
    (C.phaseCount a) hsteps
  rw [C.size_eq] at h
  unfold law success
  simp only [decide_eq_true_eq]
  rw [DependentProduct.expect_coordinate (fun j : Fin C.last => C.attemptLaw a j.val) j
    (fun history => if (RecordedHierarchy.current (C.hierarchy j.val)
      (history (Fin.last (C.phaseCount a)))).val = {C.source} then 0 else 1)]
  simpa only [ite_not] using h

theorem positive_attempt (a : ℕ) (ω : C.Outcome a) (hω : 0 < (C.law a).weight ω)
    (j : Fin C.last) : 0 < (C.attemptLaw a j.val).weight (ω j) :=
  DependentProduct.positive_coordinate _ _ hω j

theorem rounds_le_target (a bfs tau : ℕ) (htau : C.data.initial ≤ tau)
    (ω : C.Outcome a)
    (hstop : C.stop a ω ≤ firstAtLeast C.data.initial tau C.data.initial_pos) :
    C.rounds a bfs ω ≤ 4*C.budget a bfs*tau :=
  Doubling.totalRounds_le_four_target C.data.initial_pos htau
    (C.initialization_bound a bfs) (fun _ _ => le_rfl) hstop

/-- The actual recorded-history algorithm has the claimed high-probability
stopping-time bound, using no own-paper lemma as an axiom. -/
theorem runtime_tail (a bfs tau : ℕ) (htau : C.data.initial ≤ tau)
    (hpacking : C.PackingAbove tau) :
    (C.law a).expect (fun ω => if 4*C.budget a bfs*tau < C.rounds a bfs ω then 1 else 0) ≤
      (C.data.n:ℝ)^(-((a:ℝ)+1)) := by
  let j := firstAtLeast C.data.initial tau C.data.initial_pos
  by_cases hj : j < C.last
  · have hp := hpacking j (firstAtLeast_spec C.data.initial tau C.data.initial_pos)
    calc
      _ ≤ (C.law a).expect (fun ω => if C.success a ω ⟨j,hj⟩ then 0 else 1) := by
        apply Distribution.expect_mono
        intro ω
        by_cases hlate : 4*C.budget a bfs*tau < C.rounds a bfs ω
        · have hs : j < C.stop a ω := by
            by_contra hs
            exact Nat.not_lt_of_ge (C.rounds_le_target a bfs tau htau ω (Nat.le_of_not_gt hs)) hlate
          have hf := FiniteDoubling.coordinate_false_of_late (C.success a ω) hj hs
          simp [hlate,hf]
        · simp only [hlate,if_false]
          cases C.success a ω ⟨j,hj⟩ <;> norm_num
      _ ≤ _ := C.failure_at a ⟨j,hj⟩ hp
  · have hbound (ω : C.Outcome a) : C.rounds a bfs ω ≤ 4*C.budget a bfs*tau := by
      apply C.rounds_le_target a bfs tau htau ω
      have hs := C.stop_le_fallback a ω
      omega
    have heq : (fun ω : C.Outcome a => if 4*C.budget a bfs*tau < C.rounds a bfs ω then (1:ℝ) else 0) =
        fun _ => 0 := by
      funext ω
      simp [not_lt.mpr (hbound ω)]
    rw [heq,Distribution.expect_const]
    positivity

end Context
end
end Congest.Runtime
