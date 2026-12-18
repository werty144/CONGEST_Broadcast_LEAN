import Congest.NetworkMatrix
import Congest.PathComparator
import Congest.AccurateSteps

/-!
The actual graph comparator is embedded into the actual optimization matrix.
In particular, the comparator objective and mass bounds are not hypotheses
about an arbitrary vector: they follow from the concrete simple paths.
-/

namespace Congest.GraphOptimizer

open Finset NetworkMatrix
open CongestBroadcast.Optimization
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {red blue : Set V}

theorem sum_restrict {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p] (f : T → ℝ)
    (hzero : ∀ a, ¬p a → f a = 0) :
    (∑ a : {a // p a}, f a.val) = ∑ a, f a := by
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have h0 : (∑ a : {a // ¬p a}, f a.val) = 0 :=
    Finset.sum_eq_zero (fun a _ => hzero a.val a.property)
  rwa [h0, add_zero] at h

theorem matrix_action (f : V × V → ℝ) (q : V → ℝ)
    (hf : ∀ e, ¬(G.Adj e.1 e.2 ∧ e.1 ∉ blue) → f e = 0)
    (hq : ∀ a, a ∉ red → q a = 0) (v : Row blue) :
    matVec (matrix G red blue)
      (Sum.elim (fun e : Arc G blue => f e.val) (fun a : Injection red => q a.val)) v =
      (∑ b, f (v.val,b)) - (∑ a, f (a,v.val)) - q v.val := by
  unfold matVec
  rw [Fintype.sum_sum_type]
  simp only [matrix, Sum.elim_inl, Sum.elim_inr, neg_mul]
  rw [sum_restrict (fun e : V×V => G.Adj e.1 e.2 ∧ e.1 ∉ blue)
      (fun e => (delta v e.1-delta v e.2)*f e)
      (fun e he => by dsimp only; rw [hf e he]; ring)]
  have hqsum : (∑ a : Injection red, -(delta v a.val*q a.val)) =
      ∑ a, -(delta v a*q a) :=
    sum_restrict (fun a => a ∈ red) (fun a => -(delta v a*q a))
      (fun a ha => by dsimp only; rw [hq a ha]; ring)
  rw [hqsum, Fintype.sum_prod_type]
  simp_rw [sub_mul, sum_sub_distrib]
  have hout : (∑ a, ∑ b, delta v a*f (a,b)) = ∑ b, f (v.val,b) := by
    simp [delta, ite_mul]
  have hin : (∑ a, ∑ b, delta v b*f (a,b)) = ∑ a, f (a,v.val) := by
    rw [sum_comm]
    simp [delta, ite_mul]
  rw [hout, hin]
  simp [delta, ite_mul, sub_eq_add_neg]

variable {I : Type*} [Fintype I]

def pathVector (P : PathComparator.Family G I) : Variable G red blue → ℕ
  | .inl e => P.flow e.val.1 e.val.2
  | .inr a => P.injection a.val

omit [Fintype V] in
theorem path_flow_zero (P : PathComparator.Family G I)
    {r H C : ℕ} (hP : PathComparator.IsComparator P red blue r H C) (e : V×V)
    (he : ¬(G.Adj e.1 e.2 ∧ e.1 ∉ blue)) : P.flow e.1 e.2 = 0 := by
  by_cases ha : G.Adj e.1 e.2
  · have hb : e.1 ∈ blue := by by_contra hb; exact he ⟨ha,hb⟩
    exact P.flow_zero_from_blue blue hP.no_blue_tail _ _ hb
  · exact P.flow_zero_of_not_adj _ _ ha

theorem path_arc_sum (P : PathComparator.Family G I)
    {r H C : ℕ} (hP : PathComparator.IsComparator P red blue r H C) :
    (∑ e : Arc G blue, (P.flow e.val.1 e.val.2:ℝ)) = (P.volume:ℝ) := by
  have h := sum_restrict (fun e : V×V => G.Adj e.1 e.2 ∧ e.1 ∉ blue)
    (fun e => (P.flow e.1 e.2:ℝ)) (fun e he => by dsimp only; rw [path_flow_zero P hP e he]; norm_num)
  simpa [PathComparator.Family.volume, Fintype.sum_prod_type, Nat.cast_sum] using h

theorem path_injection_sum (P : PathComparator.Family G I)
    {r H C : ℕ} (hP : PathComparator.IsComparator P red blue r H C) :
    (∑ a : Injection red, (P.injection a.val:ℝ)) = (P.injected:ℝ) := by
  have h := sum_restrict (fun a : V => a ∈ red) (fun a => (P.injection a:ℝ))
    (fun a ha => by dsimp only; rw [P.injection_zero_outside red hP.start_red _ ha]; norm_num)
  simpa [PathComparator.Family.injected, Nat.cast_sum] using h

theorem pathVector_mass (P : PathComparator.Family G I)
    {r H C : ℕ} (hP : PathComparator.IsComparator P red blue r H C) :
    (∑ j : Variable G red blue, (pathVector P j:ℝ)) = (P.volume:ℝ)+(P.injected:ℝ) := by
  rw [Fintype.sum_sum_type]
  change (∑ e : Arc G blue, (P.flow e.val.1 e.val.2:ℝ))+
    (∑ a : Injection red, (P.injection a.val:ℝ)) = _
  rw [path_arc_sum P hP, path_injection_sum P hP]

theorem pathVector_balance (P : PathComparator.Family G I)
    {r H C : ℕ} (hP : PathComparator.IsComparator P red blue r H C) (v : Row blue) :
    matVec (matrix G red blue) (fun j => (pathVector P j:ℝ)) v = 0 := by
  have heq : (fun j : Variable G red blue => (pathVector P j:ℝ)) =
      Sum.elim (fun e : Arc G blue => (P.flow e.val.1 e.val.2:ℝ))
        (fun a : Injection red => (P.injection a.val:ℝ)) := by
    funext j
    cases j <;> rfl
  rw [heq, matrix_action (fun e => (P.flow e.1 e.2:ℝ)) (fun a => (P.injection a:ℝ))
    (fun e he => by dsimp only; rw [path_flow_zero P hP e he]; norm_num)
    (fun a ha => by dsimp only; rw [P.injection_zero_outside red hP.start_red _ ha]; norm_num)]
  have h := P.conservative_outside blue hP.finish_blue v.val v.property
  have hr : (P.outflow v.val:ℝ) = (P.inflow v.val:ℝ)+(P.injection v.val:ℝ) := by exact_mod_cast h
  simp only [PathComparator.Family.outflow,PathComparator.Family.inflow,Nat.cast_sum] at hr
  linarith

theorem pathVector_objective (P : PathComparator.Family G I)
    {r H C : ℕ} (hP : PathComparator.IsComparator P red blue r H C) :
    CongestBroadcast.Optimization.objective (matrix G red blue) (cost G red blue (H:ℝ))
      (fun j => (pathVector P j:ℝ)) = P.objective blue H := by
  unfold CongestBroadcast.Optimization.objective CongestBroadcast.Optimization.oneNorm
  have hb : (∑ v : Row blue, |matVec (matrix G red blue) (fun j => (pathVector P j:ℝ)) v|) = 0 := by
    simp [pathVector_balance P hP]
  rw [hb,zero_add, P.objective_eq blue H hP.finish_blue]
  unfold dot
  rw [Fintype.sum_sum_type]
  simp only [cost,pathVector]
  rw [← Finset.mul_sum, ← Finset.mul_sum, path_arc_sum P hP, path_injection_sum P hP,
    P.injected_eq]
  ring

theorem pathVector_bounds (P : PathComparator.Family G I)
    {r H : ℕ} (hP : PathComparator.IsComparator P red blue r H 4) (hH : 0 < H) :
    (∀ j : Variable G red blue, (pathVector P j:ℝ) ≤ upper G red blue (r:ℝ) j) ∧
    (∑ j : Variable G red blue, (pathVector P j:ℝ)) ≤ ((H:ℝ)+1)*(Fintype.card I:ℝ) ∧
    CongestBroadcast.Optimization.objective (matrix G red blue) (cost G red blue (H:ℝ))
      (fun j => (pathVector P j:ℝ)) ≤ -(3*(Fintype.card I:ℝ)/8) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    cases j with
    | inl e =>
      change (P.flow e.val.1 e.val.2:ℝ) ≤ 4
      exact_mod_cast P.flow_le hP.simple hP.congestion_le e.val.1 e.val.2
    | inr a =>
      change (P.injection a.val:ℝ) ≤ (r:ℝ)
      exact_mod_cast hP.injection_le a.val
  · rw [pathVector_mass P hP]
    exact_mod_cast P.mass_le hP.length_le
  · rw [pathVector_objective P hP]
    have h := P.objective_le blue hH hP.finish_blue hP.length_le
    linarith

section Output

variable (G : SimpleGraph V) (red blue : Set V) (r H : ℕ)
variable (hn : 2 ≤ Fintype.card V) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V)
variable (hd : Disjoint red blue) (hneighbors : ∀ v : V, ∃ u, G.Adj v u)

include hn hr hrn in
private theorem lower_capacity (j : Variable G red blue) :
    1 ≤ upper G red blue (r:ℝ) j :=
  (upper_bounds G red blue (n := (Fintype.card V:ℝ))
    (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
    (by exact_mod_cast hr) (by exact_mod_cast hrn) j).1

include hn hr hrn in
private theorem upper_capacity (j : Variable G red blue) :
    upper G red blue (r:ℝ) j ≤ 4*(Fintype.card V:ℝ) :=
  (upper_bounds G red blue (n := (Fintype.card V:ℝ))
    (by exact_mod_cast (show 1 ≤ Fintype.card V by omega))
    (by exact_mod_cast hr) (by exact_mod_cast hrn) j).2

/-- The output depends only on the graph, colors, capacities and horizon.
It is independent of every comparison path family used in the analysis. -/
def output : Variable G red blue → ℝ :=
  Pseudoflow.rounded (Fintype.card V:ℝ)
    (MirrorProx.primal (AccurateSteps.gridRun (Fintype.card V) hn
      (matrix G red blue) (cost G red blue (H:ℝ)) (upper G red blue (r:ℝ))
      (lower_capacity G red blue r hn hr hrn)
      (upper_capacity G red blue r hn hr hrn)
      (fun j => (column_bounds G red blue hd j).1)
      (row_positive G red blue hneighbors)
      (fun j => (column_bounds G red blue hd j).2)
      (row_bound G red blue)
      (AccurateSteps.iterationCount (Fintype.card V) (H:ℝ))).average)

theorem output_feasible (hH : 0 < H) :
    ∀ j, 0 ≤ output G red blue r H hn hr hrn hd hneighbors j ∧
      output G red blue r H hn hr hrn hd hneighbors j ≤ upper G red blue (r:ℝ) j := by
  exact AccurateSteps.concrete_optimizer_feasible (Fintype.card V) hn
    (H := (H:ℝ)) (by exact_mod_cast hH) (matrix G red blue) (cost G red blue (H:ℝ))
    (upper G red blue (r:ℝ)) (lower_capacity G red blue r hn hr hrn)
    (upper_capacity G red blue r hn hr hrn)
    (fun j => (column_bounds G red blue hd j).1)
    (row_positive G red blue hneighbors)
    (fun j => (column_bounds G red blue hd j).2) (row_bound G red blue)

/-- Appendix A.2 specialized to the graph's actual simple path comparator. -/
theorem output_bound (hH : 0 < H) (P : PathComparator.Family G I)
    (hP : PathComparator.IsComparator P red blue r H 4) (hI : 0 < Fintype.card I) :
    CongestBroadcast.Optimization.objective (matrix G red blue) (cost G red blue (H:ℝ))
      (output G red blue r H hn hr hrn hd hneighbors) ≤ -(Fintype.card I:ℝ)/4 := by
  have hHreal : (1:ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨hstar,hmass,hobj⟩ := pathVector_bounds P hP hH
  exact AccurateSteps.concrete_optimizer_bound (Fintype.card V) hn hHreal
    (by exact_mod_cast hI) (matrix G red blue) (cost G red blue (H:ℝ))
    (upper G red blue (r:ℝ)) (lower_capacity G red blue r hn hr hrn)
    (upper_capacity G red blue r hn hr hrn)
    (fun j => (column_bounds G red blue hd j).1)
    (row_positive G red blue hneighbors)
    (fun j => (column_bounds G red blue hd j).2) (row_bound G red blue)
    (cost_bound G red blue hHreal)
    (by exact_mod_cast variable_count G red blue)
    (by exact_mod_cast row_count blue)
    (pathVector P) hstar hmass hobj

end Output

end
end Congest.GraphOptimizer
