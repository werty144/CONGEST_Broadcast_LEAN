import Congest.NetworkMatrix
import Congest.Sampling
import Congest.Optimization

/-!
# From the graph optimizer's vector to the actual token flow

The coordinates are the graph arcs and red injections of `NetworkMatrix`.
This file constructs the `Sampling.Flow` and its labelled blue exits by looking
up those coordinates, and proves that the two definitions of the objective
are identical.
-/

namespace Congest.FlowBridge

open scoped BigOperators
open NetworkMatrix
open CongestBroadcast

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (red blue : Set V) (x : Variable G red blue → ℝ)

abbrev Blue (blue : Set V) := {v : V // v ∈ blue}

def edgeValue (u : Row blue) (v : V) : ℝ :=
  if h : G.Adj u.val v then x (.inl ⟨(u.val, v), h, u.property⟩) else 0

def injectionValue (u : Row blue) : ℝ :=
  if h : u.val ∈ red then x (.inr ⟨u.val, h⟩) else 0

omit [Fintype V] [DecidableEq V] in
theorem edgeValue_nonneg (hx : ∀ j, 0 ≤ x j) (u : Row blue) (v : V) :
    0 ≤ edgeValue G red blue x u v := by
  unfold edgeValue
  split_ifs
  · exact hx _
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem injectionValue_nonneg (hx : ∀ j, 0 ≤ x j) (u : Row blue) :
    0 ≤ injectionValue G red blue x u := by
  unfold injectionValue
  split_ifs
  · exact hx _
  · exact le_rfl

def flow (hx : ∀ j, 0 ≤ x j) : Sampling.Flow (Row blue) where
  injection := injectionValue G red blue x
  arc u v := edgeValue G red blue x u v.val
  sink u := ∑ b : Blue blue, edgeValue G red blue x u b.val
  injection_nonneg := injectionValue_nonneg G red blue x hx
  arc_nonneg u v := edgeValue_nonneg G red blue x hx u v.val
  sink_nonneg u := Finset.sum_nonneg fun b _ => edgeValue_nonneg G red blue x hx u b.val

def exits (hx : ∀ j, 0 ≤ x j) : (flow G red blue x hx).Exits (Blue blue) where
  arc u b := edgeValue G red blue x u b.val
  nonneg u b := edgeValue_nonneg G red blue x hx u b.val
  total _ := rfl

omit [Fintype V] [DecidableEq V] in
theorem edgeValue_le_four {r : ℝ} (hx : ∀ j, x j ≤ upper G red blue r j)
    (u : Row blue) (v : V) : edgeValue G red blue x u v ≤ 4 := by
  unfold edgeValue
  split_ifs
  · exact hx _
  · norm_num

omit [Fintype V] [DecidableEq V] in
theorem injectionValue_le {r : ℝ} (hr : 0 ≤ r) (hx : ∀ j, x j ≤ upper G red blue r j)
    (u : Row blue) : injectionValue G red blue x u ≤ r := by
  unfold injectionValue
  split_ifs
  · exact hx _
  · exact hr

omit [Fintype V] [DecidableEq V] in
theorem injectionValue_zero (u : Row blue) (hu : u.val ∉ red) :
    injectionValue G red blue x u = 0 := by simp [injectionValue, hu]

omit [Fintype V] [DecidableEq V] in
theorem positive_edge_adj (u : Row blue) (v : V)
    (h : 0 < edgeValue G red blue x u v) : G.Adj u.val v := by
  by_contra hn
  simp [edgeValue, hn] at h

/-- The lookup is exactly a coordinate sum with endpoint indicators. -/
theorem edgeValue_eq_sum (u : Row blue) (v : V) :
    edgeValue G red blue x u v =
      ∑ e : Arc G blue, delta u e.val.1 * (if v = e.val.2 then 1 else 0) * x (.inl e) := by
  by_cases h : G.Adj u.val v
  · let e₀ : Arc G blue := ⟨(u.val, v), h, u.property⟩
    have heq : (∑ e : Arc G blue,
        delta u e.val.1 * (if v = e.val.2 then 1 else 0) * x (.inl e)) =
        delta u e₀.val.1 * (if v = e₀.val.2 then 1 else 0) * x (.inl e₀) := by
      apply Finset.sum_eq_single e₀
      · intro e _ hne
        by_cases ht : u.val = e.val.1
        · by_cases hh : v = e.val.2
          · have he : e = e₀ := Subtype.ext (Prod.ext ht.symm hh.symm)
            exact False.elim (hne he)
          · simp [delta, ht, hh]
        · simp [delta, ht]
      · simp
    rw [heq]
    simp [edgeValue, h, e₀, delta]
  · rw [edgeValue, dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro e _
    by_cases ht : u.val = e.val.1
    · by_cases hh : v = e.val.2
      · exact False.elim (h (ht.symm ▸ hh.symm ▸ e.property.1))
      · simp [delta, ht, hh]
    · simp [delta, ht]

theorem injectionValue_eq_sum (u : Row blue) :
    injectionValue G red blue x u = ∑ a : Injection red, delta u a.val * x (.inr a) := by
  by_cases h : u.val ∈ red
  · let a₀ : Injection red := ⟨u.val, h⟩
    have heq : (∑ a : Injection red, delta u a.val * x (.inr a)) =
        delta u a₀.val * x (.inr a₀) := by
      apply Finset.sum_eq_single a₀
      · intro a _ hne
        have ha : u.val ≠ a.val := fun hh => hne (Subtype.ext hh.symm)
        simp [delta, ha]
      · simp
    rw [heq]
    simp [injectionValue, h, a₀, delta]
  · rw [injectionValue, dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have ha : u.val ≠ a.val := fun hh => h (hh.symm ▸ a.property)
    simp [delta, ha]

omit [DecidableEq V] in
theorem sum_partition (f : V → ℝ) :
    (∑ u : Row blue, f u.val) + (∑ b : Blue blue, f b.val) = ∑ v, f v := by
  simpa [add_comm] using Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ blue) f

theorem outflow_eq (hx : ∀ j, 0 ≤ x j) (u : Row blue) :
    (flow G red blue x hx).outflow u = ∑ e : Arc G blue, delta u e.val.1 * x (.inl e) := by
  change (∑ v : Row blue, edgeValue G red blue x u v.val) +
    (∑ b : Blue blue, edgeValue G red blue x u b.val) = _
  rw [sum_partition blue (edgeValue G red blue x u)]
  simp_rw [edgeValue_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_ite, ite_mul]

theorem inflow_eq (hx : ∀ j, 0 ≤ x j) (v : Row blue) :
    (flow G red blue x hx).inflow v = ∑ e : Arc G blue, delta v e.val.2 * x (.inl e) := by
  change (∑ u : Row blue, edgeValue G red blue x u v.val) = _
  simp_rw [edgeValue_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_delta]
  simp [e.property.2, delta]

theorem imbalance_eq (hx : ∀ j, 0 ≤ x j) (v : Row blue) :
    (flow G red blue x hx).outflow v - (flow G red blue x hx).inflow v -
      (flow G red blue x hx).injection v =
        Optimization.matVec (matrix G red blue) x v := by
  rw [outflow_eq, inflow_eq]
  change _ - _ - injectionValue G red blue x v = _
  rw [injectionValue_eq_sum]
  simp only [Optimization.matVec, matrix, Fintype.sum_sum_type, sub_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

theorem volume_eq (hx : ∀ j, 0 ≤ x j) :
    (flow G red blue x hx).volume = ∑ e : Arc G blue, x (.inl e) := by
  unfold Sampling.Flow.volume
  simp_rw [outflow_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul, sum_delta]
  simp [e.property.2]

theorem injectionTotal_eq (hx : ∀ j, 0 ≤ x j) (hdisjoint : Disjoint red blue) :
    (flow G red blue x hx).injectionTotal = ∑ a : Injection red, x (.inr a) := by
  change (∑ u : Row blue, injectionValue G red blue x u) = _
  simp_rw [injectionValue_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_mul, sum_delta]
  have ha : a.val ∉ blue := Set.disjoint_left.mp hdisjoint a.property
  simp [ha]

theorem defect_eq (hx : ∀ j, 0 ≤ x j) :
    (flow G red blue x hx).defect = Optimization.oneNorm (Optimization.matVec (matrix G red blue) x) := by
  unfold Sampling.Flow.defect Optimization.oneNorm
  simp only [imbalance_eq]

omit [DecidableEq V] in
theorem cost_eq (H : ℝ) :
    Optimization.dot (cost G red blue H) x =
      (∑ e : Arc G blue, x (.inl e)) / (8 * H) - (∑ a : Injection red, x (.inr a)) / 2 := by
  simp only [Optimization.dot, Fintype.sum_sum_type, cost]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The optimizer's objective and the sampling objective are the same real
number on the constructed pseudoflow. -/
theorem objective_eq (hx : ∀ j, 0 ≤ x j) (hdisjoint : Disjoint red blue) (H : ℕ) :
    (flow G red blue x hx).objective H =
      Optimization.objective (matrix G red blue) (cost G red blue H) x := by
  unfold Sampling.Flow.objective Optimization.objective
  rw [defect_eq, volume_eq, injectionTotal_eq G red blue x hx hdisjoint, cost_eq]
  ring

/-- Labels for active and blue vertices are just a partition of the graph's
vertex set; no additional graph vertices are introduced. -/
def untag : Row blue ⊕ Blue blue → V
  | .inl u => u.val
  | .inr b => b.val

omit [Fintype V] [DecidableEq V] in
theorem untag_injective : Function.Injective (untag blue) := by
  intro a b h
  cases a with
  | inl u => cases b with
    | inl v => exact congrArg Sum.inl (Subtype.ext h)
    | inr v =>
      change u.val = v.val at h
      exact False.elim (u.property (h.symm ▸ v.property))
  | inr u => cases b with
    | inl v =>
      change u.val = v.val at h
      exact False.elim (v.property (h ▸ u.property))
    | inr v => exact congrArg Sum.inr (Subtype.ext h)

omit [Fintype V] [DecidableEq V] in
theorem untag_surjective : Function.Surjective (untag blue) := by
  intro v
  by_cases h : v ∈ blue
  · exact ⟨.inr ⟨v, h⟩, rfl⟩
  · exact ⟨.inl ⟨v, h⟩, rfl⟩

def labelEquiv : (Row blue ⊕ Blue blue) ≃ V :=
  Equiv.ofBijective (untag blue) ⟨untag_injective blue, untag_surjective blue⟩

def labelledGraph : SimpleGraph (Row blue ⊕ Blue blue) := G.comap (untag blue)

omit [DecidableEq V] in
theorem directedArc_le_four (hx : ∀ j, 0 ≤ x j) {r : ℝ}
    (hupper : ∀ j, x j ≤ upper G red blue r j) (a b : Row blue ⊕ Blue blue) :
    (exits G red blue x hx).directedArc a b ≤ 4 := by
  cases a with
  | inl u => cases b with
    | inl v => exact edgeValue_le_four G red blue x hupper u v.val
    | inr v => exact edgeValue_le_four G red blue x hupper u v.val
  | inr u => norm_num [Sampling.Flow.Exits.directedArc]

theorem undirectedArc_le_eight (hx : ∀ j, 0 ≤ x j) {r : ℝ}
    (hupper : ∀ j, x j ≤ upper G red blue r j) (a b : Row blue ⊕ Blue blue) :
    (exits G red blue x hx).directedArc a b +
      (exits G red blue x hx).directedArc b a ≤ 8 := by
  have h₁ := directedArc_le_four G red blue x hx hupper a b
  have h₂ := directedArc_le_four G red blue x hx hupper b a
  linarith

omit [DecidableEq V] in
theorem positive_directedArc_adj (hx : ∀ j, 0 ≤ x j) (a b : Row blue ⊕ Blue blue)
    (h : 0 < (exits G red blue x hx).directedArc a b) :
    (labelledGraph G blue).Adj a b := by
  cases a with
  | inl u => cases b with
    | inl v => exact positive_edge_adj G red blue x u v.val h
    | inr v => exact positive_edge_adj G red blue x u v.val h
  | inr u => simp [Sampling.Flow.Exits.directedArc] at h

/-- Any positive-probability transition from an active token to a vertex
label follows an actual graph edge. -/
theorem positive_kernel_vertex_adj (hx : ∀ j, 0 ≤ x j) (t : ℕ) (u : Row blue)
    (b : Row blue ⊕ Blue blue)
    (h : 0 < ((exits G red blue x hx).kernel t (.inl u)).weight
      (Sampling.Flow.Exits.vertex b)) :
    (labelledGraph G blue).Adj (.inl u) b := by
  apply positive_directedArc_adj G red blue x hx
  cases b with
  | inl v =>
      change 0 < edgeValue G red blue x u v.val / (flow G red blue x hx).capacity u at h
      change 0 < edgeValue G red blue x u v.val
      rcases div_pos_iff.mp h with h | h
      · exact h.1
      · have hn := edgeValue_nonneg G red blue x hx u v.val
        linarith
  | inr v =>
      change 0 < edgeValue G red blue x u v.val / (flow G red blue x hx).capacity u at h
      change 0 < edgeValue G red blue x u v.val
      rcases div_pos_iff.mp h with h | h
      · exact h.1
      · have hn := edgeValue_nonneg G red blue x hx u v.val
        linarith

/-- A negative value certified by the optimizer transfers directly to the
sampling theorem on the graph's actual arcs. -/
theorem objective_bound (hx : ∀ j, 0 ≤ x j) (hdisjoint : Disjoint red blue)
    (H : ℕ) (X : ℝ)
    (hopt : Optimization.objective (matrix G red blue) (cost G red blue H) x ≤ -X / 4) :
    (flow G red blue x hx).objective H ≤ -X / 4 := by
  rw [objective_eq G red blue x hx hdisjoint]
  exact hopt

end
end Congest.FlowBridge
