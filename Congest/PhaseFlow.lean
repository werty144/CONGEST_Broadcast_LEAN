import Congest.Sampling

/-!
# Extending a colored flow to a common ambient state space

For different colorings, the nonblue and blue subtypes change. Zero extension
embeds the flows and their labelled exits into a fixed vertex type, allowing
one finite probability space for the whole randomized phase. The objective
and all flow totals are unchanged.
-/

namespace Congest.PhaseFlow

open scoped BigOperators
open Sampling

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex : Type*} [Fintype Vertex]

def extend (active : Set Vertex) (f : active → ℝ) (v : Vertex) : ℝ :=
  if h : v ∈ active then f ⟨v, h⟩ else 0

omit [Fintype Vertex] in
@[simp] theorem extend_at (active : Set Vertex) (f : active → ℝ) (v : active) :
    extend active f v.val = f v := by simp [extend, v.property]

omit [Fintype Vertex] in
@[simp] theorem extend_outside (active : Set Vertex) (f : active → ℝ)
    (v : Vertex) (hv : v ∉ active) : extend active f v = 0 := by simp [extend, hv]

theorem sum_extend (active : Set Vertex) (f : active → ℝ) :
    (∑ v, extend active f v) = ∑ u : active, f u := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ active) (extend active f)
  have hz : (∑ v : {v // v ∉ active}, extend active f v.val) = 0 := by
    exact Finset.sum_eq_zero fun v _ => extend_outside active f v.val v.property
  simpa only [extend_at, hz, add_zero] using h.symm

omit [Fintype Vertex] in
theorem extend_nonneg (active : Set Vertex) (f : active → ℝ) (hf : ∀ u, 0 ≤ f u) (v : Vertex) :
    0 ≤ extend active f v := by
  unfold extend
  split_ifs
  · exact hf _
  · exact le_rfl

omit [Fintype Vertex] in
theorem extend_le (active : Set Vertex) (f : active → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ u, f u ≤ C) (v : Vertex) : extend active f v ≤ C := by
  unfold extend
  split_ifs
  · exact hf _
  · exact hC

variable (active : Set Vertex) (F : Flow active)

def lifted : Flow Vertex where
  injection := extend active F.injection
  arc u v := extend active (fun a => extend active (F.arc a) v) u
  sink := extend active F.sink
  injection_nonneg := extend_nonneg active F.injection F.injection_nonneg
  arc_nonneg u v := extend_nonneg active _
    (fun a => extend_nonneg active (F.arc a) (F.arc_nonneg a) v) u
  sink_nonneg := extend_nonneg active F.sink F.sink_nonneg

theorem outflow_eq (u : Vertex) :
    (lifted active F).outflow u = extend active F.outflow u := by
  by_cases hu : u ∈ active
  · change (∑ v, extend active (fun a => extend active (F.arc a) v) u) +
        extend active F.sink u = extend active F.outflow u
    simp only [extend, dif_pos hu]
    change (∑ v, extend active (F.arc ⟨u, hu⟩) v) + F.sink ⟨u, hu⟩ = F.outflow ⟨u, hu⟩
    rw [sum_extend]
    rfl
  · simp [Flow.outflow, lifted, extend, hu]

theorem inflow_eq (v : Vertex) :
    (lifted active F).inflow v = extend active F.inflow v := by
  change (∑ u, extend active (fun a => extend active (F.arc a) v) u) = _
  rw [sum_extend]
  by_cases hv : v ∈ active
  · simp only [extend, dif_pos hv, Flow.inflow]
  · simp [extend, hv]

theorem injectionTotal_eq : (lifted active F).injectionTotal = F.injectionTotal :=
  sum_extend active F.injection

theorem volume_eq : (lifted active F).volume = F.volume := by
  unfold Flow.volume
  simp_rw [outflow_eq]
  exact sum_extend active F.outflow

theorem defect_eq : (lifted active F).defect = F.defect := by
  unfold Flow.defect
  simp_rw [outflow_eq, inflow_eq]
  change (∑ v, |extend active F.outflow v - extend active F.inflow v -
      extend active F.injection v|) = _
  have hp (v : Vertex) : |extend active F.outflow v - extend active F.inflow v -
      extend active F.injection v| =
      extend active (fun u => |F.outflow u - F.inflow u - F.injection u|) v := by
    by_cases hv : v ∈ active <;> simp [extend, hv]
  simp_rw [hp]
  exact sum_extend active _

theorem objective_eq (H : ℕ) : (lifted active F).objective H = F.objective H := by
  unfold Flow.objective
  rw [defect_eq, volume_eq, injectionTotal_eq]

theorem injection_le {r : ℝ} (hr : 0 ≤ r) (hbound : ∀ v, F.injection v ≤ r) (v : Vertex) :
    (lifted active F).injection v ≤ r := extend_le active _ hr hbound v

theorem arc_le {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u v, F.arc u v ≤ C) (u v : Vertex) :
    (lifted active F).arc u v ≤ C :=
  extend_le active _ hC (fun a => extend_le active _ hC (hbound a) v) u

variable (absorbing : Set Vertex) (L : F.Exits absorbing)

def liftedExits : (lifted active F).Exits Vertex where
  arc u v := extend active (fun a => extend absorbing (L.arc a) v) u
  nonneg u v := extend_nonneg active _
    (fun a => extend_nonneg absorbing (L.arc a) (L.nonneg a) v) u
  total u := by
    by_cases hu : u ∈ active
    · change (∑ v, extend active (fun a => extend absorbing (L.arc a) v) u) =
        extend active F.sink u
      simp only [extend, dif_pos hu]
      change (∑ v, extend absorbing (L.arc ⟨u, hu⟩) v) = F.sink ⟨u, hu⟩
      rw [sum_extend]
      exact L.total _
    · simp [lifted, extend, hu]

theorem exit_le {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u b, L.arc u b ≤ C) (u v : Vertex) :
    (liftedExits active F absorbing L).arc u v ≤ C :=
  extend_le active _ hC (fun a => extend_le absorbing _ hC (hbound a) v) u

/-- The active/absorbing label of each physical vertex for one coloring. -/
def location (absorbing : Set Vertex) (v : Vertex) : Vertex ⊕ Vertex :=
  if v ∈ absorbing then .inr v else .inl v

theorem location_injective (absorbing : Set Vertex) : Function.Injective (location absorbing) := by
  intro u v h
  have hh := congrArg (Sum.elim id id) h
  by_cases hu : u ∈ absorbing <;> by_cases hv : v ∈ absorbing <;>
    simpa [location, hu, hv] using hh

/-- Arc bounds survive the zero extension, uniformly over the labels. -/
theorem directedArc_le {C : ℝ} (hC : 0 ≤ C)
    (hactive : ∀ u v, F.arc u v ≤ C) (hexit : ∀ u b, L.arc u b ≤ C)
    (u v : Vertex ⊕ Vertex) :
    (liftedExits active F absorbing L).directedArc u v ≤ C := by
  cases u with
  | inl u => cases v with
    | inl v => exact arc_le active F hC hactive u v
    | inr v => exact exit_le active F absorbing L hC hexit u v
  | inr u => exact hC

/-- In particular, the total of the two directed values on a physical
edge is at most eight. -/
theorem edge_value_le_eight
    (hactive : ∀ u v, F.arc u v ≤ 4) (hexit : ∀ u b, L.arc u b ≤ 4)
    (u v : Vertex) :
    (liftedExits active F absorbing L).directedArc (location absorbing u) (location absorbing v) +
      (liftedExits active F absorbing L).directedArc (location absorbing v) (location absorbing u) ≤ 8 := by
  have h₁ := directedArc_le active F absorbing L (by norm_num : (0 : ℝ) ≤ 4) hactive hexit
    (location absorbing u) (location absorbing v)
  have h₂ := directedArc_le active F absorbing L (by norm_num : (0 : ℝ) ≤ 4) hactive hexit
    (location absorbing v) (location absorbing u)
  linarith

end

end Congest.PhaseFlow
