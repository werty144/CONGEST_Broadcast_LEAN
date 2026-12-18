import Congest.ResidualVendor.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Paths
import Congest.ResidualCirculation

namespace Congest.ShortSourcePaths

open scoped BigOperators
open Cslib.Algorithms.Lean.MaxFlow

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V} {Q : ℤ}

/-- A list whose consecutive vertices are adjacent is the support of a walk. -/
theorem exists_walk_support (p : List V) (hs : p.head? = some s)
    (ht : p.getLast? = some t)
    (hadj : ∀ e ∈ p.consecutivePairs, G.Adj e.1 e.2) :
    ∃ w : G.Walk s t, w.support = p := by
  induction p generalizing s with
  | nil => simp at hs
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst x
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst t
      exact ⟨.nil, rfl⟩
    | cons y ys =>
      obtain ⟨w, hw⟩ := ih (s := y) rfl (by simpa using ht)
        (fun e he => hadj e (List.mem_cons_of_mem _ he))
      exact ⟨.cons (hadj (s, y) (by simp)) w, by simp [hw]⟩

/-- The unordered edges of a walk are the images of its consecutive vertices. -/
theorem walk_edges_support (w : G.Walk s t) :
    w.edges = w.support.consecutivePairs.map (fun e => s(e.1, e.2)) := by
  induction w with
  | nil => rfl
  | @cons x y z h w ih =>
    cases w with
    | nil => rfl
    | @cons a b h' tail =>
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons,
        List.consecutivePairs_cons_cons, List.map_cons] at ih ⊢
      rw [ih]

theorem walk_edge_mem_iff (w : G.Walk s t) (x y : V) :
    s(x, y) ∈ w.edges ↔
      (x, y) ∈ w.support.consecutivePairs ∨ (y, x) ∈ w.support.consecutivePairs := by
  rw [walk_edges_support, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hab
    · exact Or.inr hab
  · rintro (h | h)
    · exact ⟨(x, y), h, rfl⟩
    · exact ⟨(y, x), h, Sym2.eq_swap⟩

theorem pair_indicator_sum (p : List V) (hp : p.Nodup) :
    (∑ x : V, ∑ y : V, if (x, y) ∈ p.consecutivePairs then 1 else 0) =
      p.consecutivePairs.length := by
  rw [← Fintype.sum_prod_type (fun e : V × V => if e ∈ p.consecutivePairs then (1 : ℕ) else 0)]
  rw [← Finset.card_filter]
  have heq : (Finset.univ.filter (fun e : V × V => e ∈ p.consecutivePairs)) =
      p.consecutivePairs.toFinset := by ext e; simp
  rw [heq, List.toFinset_card_of_nodup hp.consecutivePairs]

/-- Path length is positive when the endpoints differ. -/
theorem pair_length_pos (p : List V) (hs : p.head? = some s)
    (ht : p.getLast? = some t) (hst : s ≠ t) : 1 ≤ p.consecutivePairs.length := by
  exact List.length_pos_iff.mpr (List.consecutivePairs_ne_nil_of_head?_ne_getLast? hst hs ht)

/-- Total length of extracted paths is bounded by the volume of the flow. -/
theorem path_lengths_le_volume {I : Type*} [Fintype I] (P : I → List V)
    (hnd : ∀ i, (P i).Nodup) (flow : V → V → ℕ)
    (hcount : ∀ x y,
      (Finset.univ.filter fun i => (x, y) ∈ (P i).consecutivePairs).card ≤ flow x y) :
    (∑ i, (P i).consecutivePairs.length) ≤ ∑ x, ∑ y, flow x y := by
  calc
    _ = ∑ i, ∑ x : V, ∑ y : V, if (x, y) ∈ (P i).consecutivePairs then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (pair_indicator_sum (P i) (hnd i)).symm
    _ = ∑ x : V, ∑ y : V, ∑ i, if (x, y) ∈ (P i).consecutivePairs then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      simpa only [Finset.card_filter] using hcount x y

namespace IntegralCertificate

variable (C : IntegralCertificate G s t Q)

def network (_C : IntegralCertificate G s t Q) : Network V where
  cap x y := if G.Adj x y then 1 else 0
  s := s
  t := t

def networkFlow : C.network.Flow where
  toFun := C.flow
  le_cap := C.cap
  conserve x hxs hxt := by
    change x ≠ s at hxs
    change x ≠ t at hxt
    have hb := C.balance x
    simp only [hxs, hxt, ite_false, sub_self] at hb
    have heq : (∑ y, (C.flow y x : ℤ)) = ∑ y, (C.flow x y : ℤ) := by omega
    exact_mod_cast heq

theorem networkFlow_value (hst : s ≠ t) : C.networkFlow.value = C.amount := by
  have hb := C.balance s
  simp only [ite_true, hst, ite_false, sub_zero] at hb
  exact hb

/-- An integral certificate yields a finite family of simple vertex lists. -/
theorem exists_path_lists (hst : s ≠ t) :
    ∃ P : Fin C.amount → List V,
      (∀ i, (P i).Nodup ∧ (P i).head? = some s ∧ (P i).getLast? = some t ∧
        ∀ e ∈ (P i).consecutivePairs, 0 < C.flow e.1 e.2) ∧
      (∀ x y, (Finset.univ.filter fun i => (x, y) ∈ (P i).consecutivePairs).card ≤ C.flow x y) := by
  have hv : C.networkFlow.value.toNat = C.amount := by
    rw [C.networkFlow_value hst]
    simp
  have h := C.networkFlow.exists_flowPaths
  rw [hv] at h
  simpa only [Network.Flow.IsFlowPath, networkFlow, network] using h

end IntegralCertificate

end Congest.ShortSourcePaths
