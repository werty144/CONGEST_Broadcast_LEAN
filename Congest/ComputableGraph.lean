import Congest.ComputableSteps
import Congest.GraphOptimizer

/-!
Rational data for the actual graph problem. The input graph adjacency and
color sets are decidable finite data. All numerical data in `problem` are
rational, and their real interpretation is exactly `NetworkMatrix`.
-/

namespace Congest.ComputableGraph

open Finset NetworkMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def deltaQ {blue : Set V} (v : Row blue) (a : V) : ℚ := if v.val = a then 1 else 0

def matrixQ (G : SimpleGraph V) (red blue : Set V) (v : Row blue) : Variable G red blue → ℚ
  | .inl e => deltaQ v e.val.1 - deltaQ v e.val.2
  | .inr a => -deltaQ v a.val

def upperQ (G : SimpleGraph V) (red blue : Set V) (r : ℕ) : Variable G red blue → ℚ
  | .inl _ => 4
  | .inr _ => r

def costQ (G : SimpleGraph V) (red blue : Set V) (H : ℕ) : Variable G red blue → ℚ
  | .inl _ => 1/(8*(H:ℚ))
  | .inr _ => -1/2

omit [Fintype V] in
theorem cast_deltaQ {blue : Set V} (v : Row blue) (a : V) :
    (deltaQ v a : ℝ) = delta v a := by
  unfold deltaQ delta
  split_ifs <;> norm_num

omit [Fintype V] in
theorem cast_matrixQ (G : SimpleGraph V) (red blue : Set V) (v : Row blue)
    (j : Variable G red blue) : (matrixQ G red blue v j : ℝ) = matrix G red blue v j := by
  cases j <;> simp [matrixQ,matrix,cast_deltaQ]

omit [Fintype V] [DecidableEq V] in
theorem cast_upperQ (G : SimpleGraph V) (red blue : Set V) (r : ℕ)
    (j : Variable G red blue) : (upperQ G red blue r j : ℝ) = upper G red blue (r:ℝ) j := by
  cases j <;> simp [upperQ,upper]

omit [Fintype V] [DecidableEq V] in
theorem cast_costQ (G : SimpleGraph V) (red blue : Set V) (H : ℕ)
    (j : Variable G red blue) : (costQ G red blue H j : ℝ) = cost G red blue (H:ℝ) j := by
  cases j <;> simp [costQ,cost]

def problem (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
    [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)] (r H : ℕ)
    (hn : 2 ≤ Fintype.card V) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V)
    (hd : Disjoint (red:Set V) (blue:Set V)) (hneighbors : ∀ v : V, ∃ u, G.Adj v u) :
    ComputableSteps.Problem (Row (blue:Set V)) (Variable G (red:Set V) (blue:Set V)) where
  n := Fintype.card V
  large := hn
  A := matrixQ G red blue
  c := costQ G red blue H
  U := upperQ G red blue r
  lower j := by
    have hh := (upper_bounds G (red:Set V) (blue:Set V) (n := (Fintype.card V:ℝ)) (r := (r:ℝ))
      (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
      (by exact_mod_cast hr) (by exact_mod_cast hrn) j).1
    rw [← cast_upperQ] at hh
    exact_mod_cast hh
  upper j := by
    have hh := (upper_bounds G (red:Set V) (blue:Set V) (n := (Fintype.card V:ℝ)) (r := (r:ℝ))
      (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
      (by exact_mod_cast hr) (by exact_mod_cast hrn) j).2
    rw [← cast_upperQ] at hh
    exact_mod_cast hh
  column_pos j := by
    have hh : (0:ℝ) < ∑ v : Row (blue:Set V), |(matrixQ G red blue v j:ℝ)| := by
      convert (column_bounds G (red:Set V) (blue:Set V) hd j).1 using 1
      apply Finset.sum_congr
      · ext v; simp
      · intro v _; rw [cast_matrixQ]
    exact_mod_cast hh
  row_pos v := by
    have hh : (0:ℝ) < ∑ j : Variable G (red:Set V) (blue:Set V), |(matrixQ G red blue v j:ℝ)| := by
      convert row_positive G (red:Set V) (blue:Set V) hneighbors v using 1
      apply Finset.sum_congr
      · ext j; simp
      · intro j _; rw [cast_matrixQ]
    exact_mod_cast hh
  column_bound j := by
    have hh : (∑ v : Row (blue:Set V), |(matrixQ G red blue v j:ℝ)|) ≤ 2 := by
      convert (column_bounds G (red:Set V) (blue:Set V) hd j).2 using 1
      apply Finset.sum_congr
      · ext v; simp
      · intro v _; rw [cast_matrixQ]
    exact_mod_cast hh
  row_bound v := by
    have hh : (∑ j : Variable G (red:Set V) (blue:Set V), |(matrixQ G red blue v j:ℝ)|) ≤
        2*(Fintype.card V:ℝ) := by
      convert row_bound G (red:Set V) (blue:Set V) v using 1
      apply Finset.sum_congr
      · ext j; simp
      · intro j _; rw [cast_matrixQ]
    exact_mod_cast hh

theorem real_problem (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
    [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)] (r H : ℕ)
    (hn : 2 ≤ Fintype.card V) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V)
    (hd : Disjoint (red:Set V) (blue:Set V)) (hneighbors : ∀ v : V, ∃ u, G.Adj v u) :
    let P := problem G red blue r H hn hr hrn hd hneighbors
    P.realA = matrix G (red:Set V) (blue:Set V) ∧
      P.realc = cost G (red:Set V) (blue:Set V) (H:ℝ) ∧
      P.realU = upper G (red:Set V) (blue:Set V) (r:ℝ) := by
  refine ⟨?_,?_,?_⟩
  · funext v j
    exact cast_matrixQ G (red:Set V) (blue:Set V) v j
  · funext j
    exact cast_costQ G (red:Set V) (blue:Set V) H j
  · funext j
    exact cast_upperQ G (red:Set V) (blue:Set V) r j

section Output

variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]
variable (r H : ℕ) (hn : 2 ≤ Fintype.card V) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V)
variable (hd : Disjoint red blue) (hneighbors : ∀ v : V, ∃ u, G.Adj v u)

/-- The graph optimizer itself is a terminating rational function. -/
def outputQ : Variable G red blue → ℚ :=
  ComputableSteps.optimize (problem G red blue r H hn hr hrn hd hneighbors) H

/-- Real interpretation used by the finite-probability analysis. -/
noncomputable def output (j : Variable G red blue) : ℝ :=
  outputQ G red blue r H hn hr hrn hd hneighbors j

theorem output_feasible (hH : 0 < H) (j : Variable G red blue) :
    0 ≤ output G red blue r H hn hr hrn hd hneighbors j ∧
      output G red blue r H hn hr hrn hd hneighbors j ≤ upper G red blue (r:ℝ) j := by
  have hh := ComputableSteps.optimize_feasible
    (problem G red blue r H hn hr hrn hd hneighbors) H hH j
  change 0 ≤ outputQ G red blue r H hn hr hrn hd hneighbors j ∧
    outputQ G red blue r H hn hr hrn hd hneighbors j ≤ upperQ G red blue r j at hh
  have hhR : (0:ℝ) ≤ (outputQ G red blue r H hn hr hrn hd hneighbors j:ℝ) ∧
      (outputQ G red blue r H hn hr hrn hd hneighbors j:ℝ) ≤ (upperQ G red blue r j:ℝ) := by
    exact_mod_cast hh
  simpa only [cast_upperQ] using hhR

set_option maxHeartbeats 800000 in
theorem output_bound {I : Type*} [Fintype I] (hH : 0 < H)
    (P : PathComparator.Family G I) (hP : PathComparator.IsComparator P red blue r H 4)
    (hI : 0 < Fintype.card I) :
    CongestBroadcast.Optimization.objective (matrix G red blue) (cost G red blue (H:ℝ))
      (output G red blue r H hn hr hrn hd hneighbors) ≤ -(Fintype.card I:ℝ)/4 := by
  let Q := problem G red blue r H hn hr hrn hd hneighbors
  obtain ⟨hA,hc,hU⟩ := real_problem G red blue r H hn hr hrn hd hneighbors
  change Q.realA = _ at hA
  change Q.realc = _ at hc
  change Q.realU = _ at hU
  obtain ⟨hstar,hmass,hobj⟩ := GraphOptimizer.pathVector_bounds P hP hH
  have hcost : ∀ j, |Q.realc j| ≤ 1 := by
    rw [hc]
    exact cost_bound G red blue (by exact_mod_cast hH)
  have hJ : (Fintype.card (Variable G red blue):ℝ) ≤ (Q.n:ℝ)^2 := by
    change (Fintype.card (Variable G red blue):ℝ) ≤ (Fintype.card V:ℝ)^2
    have hh : Fintype.card (Variable G red blue) ≤ (Fintype.card V)^2 := by
      convert variable_count G red blue using 1
      exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
    exact_mod_cast hh
  have hV : (Fintype.card (Row blue):ℝ) ≤ Q.n := by
    change (Fintype.card (Row blue):ℝ) ≤ (Fintype.card V:ℝ)
    have hh : Fintype.card (Row blue) ≤ Fintype.card V := by
      convert row_count blue using 1
      exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)
    exact_mod_cast hh
  have hstar' : ∀ j, (GraphOptimizer.pathVector P j:ℝ) ≤ Q.realU j := by
    rw [hU]
    exact hstar
  have hmass' : (∑ j : Variable G red blue, (GraphOptimizer.pathVector P j:ℝ)) ≤
      ((H:ℝ)+1)*(Fintype.card I:ℝ) := by
    convert hmass using 1
    apply Finset.sum_congr
    · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
    · intro j _; rfl
  have hobj' : CongestBroadcast.Optimization.objective Q.realA Q.realc
      (fun j => (GraphOptimizer.pathVector P j:ℝ)) ≤ -(3*(Fintype.card I:ℝ)/8) := by
    rw [hA,hc]
    convert hobj using 1
    unfold CongestBroadcast.Optimization.objective CongestBroadcast.Optimization.oneNorm
      CongestBroadcast.Optimization.matVec CongestBroadcast.Optimization.dot
    congr 1
    · apply Finset.sum_congr
      · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
      · intro v _
        apply congrArg abs
        apply Finset.sum_congr
        · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
        · intro j _; rfl
    · apply Finset.sum_congr
      · exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
      · intro j _; rfl
  have hh := ComputableSteps.optimize_objective Q H hH
    (by exact_mod_cast hI : (1:ℝ) ≤ Fintype.card I) hcost hJ hV
    (GraphOptimizer.pathVector P) hstar' hmass' hobj'
  rw [hA,hc] at hh
  exact hh

end Output
end Congest.ComputableGraph
