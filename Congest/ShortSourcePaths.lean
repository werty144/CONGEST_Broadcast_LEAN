import Congest.ResidualPotential
import Congest.ResidualPathLists
import Congest.ReferenceReduction

/-! The short edge-disjoint source paths theorem, proved from finite
integral min-cost circulation and temporal cuts. -/

namespace Congest.ShortSourcePaths

open scoped BigOperators
open PathComparator
universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V}

/-- Positive total path profit forces enough paths of length at most `T`. -/
theorem short_count_bound {a T k : ℕ} (len : Fin a → ℕ)
    (hpos : ∀ i, 0 < len i)
    (hprofit : (k : ℤ) ≤ (a : ℤ) * ((T : ℤ) + 1) - ∑ i, (len i : ℤ)) :
    k ≤ T * (Finset.univ.filter fun i => len i ≤ T).card := by
  have hterms :
      (∑ i, ((T : ℤ) + 1 - len i)) ≤
      ∑ i, if len i ≤ T then (T : ℤ) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    have hp := hpos i
    split_ifs <;> omega
  have hleft : (∑ i, ((T : ℤ) + 1 - len i)) =
      (a : ℤ) * ((T : ℤ) + 1) - ∑ i, (len i : ℤ) := by
    simp [Finset.sum_sub_distrib]
  have hright : (∑ i, if len i ≤ T then (T : ℤ) else 0) =
      (T : ℤ) * (Finset.univ.filter fun i => len i ≤ T).card := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [hleft, hright] at hterms
  have h := hprofit.trans hterms
  exact_mod_cast h

/-- The integer temporal cut inequality yields `ceil(k/T)` simple,
edge-disjoint source-to-target paths of at most `T` edges each. -/
theorem short_paths_of_integer_cut {T k : ℕ} (hT : 0 < T) (hst : s ≠ t)
    (hcut : TemporalCuts.IntegerCutCondition G s t T k) :
    ∃ P : Family G (Fin (k ⌈/⌉ T)),
      (∀ i, P.start i = s) ∧ (∀ i, P.finish i = t) ∧
      (∀ i, (P.walk i).IsPath) ∧ (∀ i, (P.walk i).length ≤ T) ∧
      (∀ e, P.congestion e ≤ 1) := by
  classical
  obtain ⟨C⟩ := exists_integralCertificate (G := G) (Q := (T : ℤ) + 1) hst
  obtain ⟨P, hP, hcount⟩ := C.exists_path_lists hst
  have hw_exists (i : Fin C.amount) : ∃ w : G.Walk s t, w.support = P i := by
    apply exists_walk_support (P i) (hP i).2.1 (hP i).2.2.1
    intro e he
    have hp := (hP i).2.2.2 e he
    by_contra hn
    have hz := C.flow_zero e.1 e.2 hn
    omega
  choose w hw using hw_exists
  let F : Family G (Fin C.amount) :=
    { start := fun _ => s, finish := fun _ => t, walk := w }
  have hsimple (i : Fin C.amount) : (w i).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hw]
    exact (hP i).1
  have hlen (i : Fin C.amount) : (w i).length = (P i).consecutivePairs.length := by
    have h1 := (w i).length_support
    rw [hw] at h1
    have h2 := List.length_consecutivePairs (P i)
    omega
  have hcongestion : ∀ e, F.congestion e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      change (∑ i, if s(x, y) ∈ (w i).edges then 1 else 0) ≤ 1
      calc
        _ ≤ ∑ i, ((if (x, y) ∈ (P i).consecutivePairs then 1 else 0) +
            (if (y, x) ∈ (P i).consecutivePairs then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [walk_edge_mem_iff, hw]
          by_cases hx : (x, y) ∈ (P i).consecutivePairs <;>
            by_cases hy : (y, x) ∈ (P i).consecutivePairs <;> simp [hx, hy]
        _ = (Finset.univ.filter fun i => (x, y) ∈ (P i).consecutivePairs).card +
            (Finset.univ.filter fun i => (y, x) ∈ (P i).consecutivePairs).card := by
          simp only [Finset.sum_add_distrib, Finset.card_filter]
        _ ≤ C.flow x y + C.flow y x := Nat.add_le_add (hcount x y) (hcount y x)
        _ ≤ 1 := C.pair_flow_le_one x y
  have hvolume : (∑ i, (w i).length) ≤ ∑ x, ∑ y, C.flow x y := by
    simp_rw [hlen]
    exact path_lengths_le_volume P (fun i => (hP i).1) C.flow hcount
  have hprofit : (k : ℤ) ≤ (C.amount : ℤ) * ((T : ℤ) + 1) -
      ∑ i, ((w i).length : ℤ) := by
    have hc := C.cut_profit hcut
    have hv : (∑ i, ((w i).length : ℤ)) ≤ ∑ x, ∑ y, (C.flow x y : ℤ) := by
      exact_mod_cast hvolume
    omega
  have hpositive (i : Fin C.amount) : 0 < (w i).length := by
    rw [hlen]
    exact pair_length_pos (P i) (hP i).2.1 (hP i).2.2.1 hst
  let short : Finset (Fin C.amount) := Finset.univ.filter fun i => (w i).length ≤ T
  have hcard : k ⌈/⌉ T ≤ short.card :=
    (ceilDiv_le_iff_le_mul hT).mpr (short_count_bound (fun i => (w i).length) hpositive hprofit)
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (k ⌈/⌉ T)) (β := {i // i ∈ short}) (by simpa using hcard)
  let R : Family G (Fin (k ⌈/⌉ T)) :=
    { start := fun _ => s, finish := fun _ => t, walk := fun i => w (pick i).val }
  refine ⟨R, fun _ => rfl, fun _ => rfl, fun i => hsimple _, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (pick i).property).2
  · intro e
    apply (F.congestion_le_of_injective_selection R (fun i => (pick i).val)
      (Subtype.val_injective.comp pick.injective) (fun _ _ h => h) e).trans
    exact hcongestion e

/-- All target cuts together give exactly the `SourcePaths` interface
used by the broadcast proof. -/
theorem sourcePaths_of_integer_cut {source : V} {T k : ℕ} (hT : 0 < T)
    (hcut : ∀ v, v ≠ source → TemporalCuts.IntegerCutCondition G source v T k) :
    ReferenceReduction.SourcePaths G source k T := by
  intro v hv
  exact short_paths_of_integer_cut hT hv.symm (hcut v hv)

end Congest.ShortSourcePaths
