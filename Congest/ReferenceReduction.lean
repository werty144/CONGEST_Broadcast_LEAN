import Congest.GraphData

/-!
Precise interfaces for the path facts quoted from related work, and their
reduction to the hypotheses of the proved algorithm. `SourcePaths` is the
form of [12, Lemma 8] used here. `TerminalPacking` is the short-path multiset
statement identified in Appendix B as appearing in the proof of [12,
Theorem 2]. No optimizer, progress, installation or delivery fact is assumed.
-/

namespace Congest.ReferenceReduction

open scoped BigOperators
open PathComparator
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

def SourcePaths (G : SimpleGraph V) (source : V) (k tau : ℕ) : Prop :=
  ∀ v, v ≠ source → ∃ P : Family G (Fin (k ⌈/⌉ tau)),
    (∀ i, P.start i=source) ∧ (∀ i, P.finish i=v) ∧
    (∀ i, (P.walk i).IsPath) ∧ (∀ i, (P.walk i).length ≤ tau) ∧
    (∀ e, P.congestion e ≤ 1)

def TerminalPacking (G : SimpleGraph V) (source : V) (k tau : ℕ) : Prop :=
  ∀ W : Finset V, source∈W → ∃ M : ℕ, ∃ P : Family G (Fin M),
    (∀ i, (P.walk i).IsPath) ∧ (∀ i, (P.walk i).length ≤ 4*tau) ∧
    (∀ e, P.congestion e ≤ 4) ∧
    (∀ v∈W, v≠source → k ⌈/⌉ tau ≤ P.incidentCount v) ∧
    (∀ i, P.start i≠P.finish i) ∧ (∀ i, P.start i∈W ∧ P.finish i∈W)

theorem ceilDiv_pos {k tau : ℕ} (hk : 0 < k) (htau : 0 < tau) : 0 < k ⌈/⌉ tau := by
  by_contra h
  have hzero : k ⌈/⌉ tau ≤ 0 := Nat.le_of_not_gt h
  have hh := (ceilDiv_le_iff_le_mul htau).mp hzero
  simp only [Nat.mul_zero] at hh
  omega

theorem source_paths_le_degree {G : SimpleGraph V} {I : Type*} [Fintype I]
    (P : Family G I) (source : V) (hs : ∀ i, P.start i=source)
    (ht : ∀ i, P.finish i≠source) (hp : ∀ i, (P.walk i).IsPath)
    (hc : ∀ e, P.congestion e ≤ 1) : Fintype.card I ≤ G.degree source := by
  have hinj : P.injection source=Fintype.card I := by simp [Family.injection,hs]
  have habs : P.absorption source=0 := by simp [Family.absorption,ht]
  have hbalance := P.balance source
  rw [hinj,habs,Nat.add_zero] at hbalance
  have hflow (v : V) : P.flow source v ≤ if G.Adj source v then 1 else 0 := by
    by_cases h : G.Adj source v
    · simpa [h] using P.flow_le hp hc source v
    · rw [P.flow_zero_of_not_adj source v h]
      simp
  have hout : P.outflow source ≤ G.degree source := by
    calc
      _ ≤ ∑ v : V, if G.Adj source v then 1 else 0 := Finset.sum_le_sum (fun v _ => hflow v)
      _ = G.degree source := by
        rw [Finset.sum_boole]
        apply congrArg Finset.card
        ext v
        simp
  omega

theorem source_paths_initial_bound (G : SimpleGraph V) (hG : G.Connected) (source : V)
    (k tau : ℕ) (hk : 0 < k) (htau : 0 < tau) (hn : 2 ≤ Fintype.card V)
    (hpaths : SourcePaths G source k tau) :
    (GraphData.data G hG source k hk hn).initial ≤ tau := by
  have hr : 0 < k ⌈/⌉ tau := ceilDiv_pos hk htau
  have hR : GraphData.radius G source ≤ tau := by
    apply Finset.sup_le
    intro v _
    by_cases hv : v=source
    · subst v
      simp [SimpleGraph.dist_self]
    · obtain ⟨P,hs,hf,hp,hlen,hc⟩ := hpaths v hv
      let i : Fin (k ⌈/⌉ tau) := ⟨0,hr⟩
      have hdist := G.dist_le (P.walk i)
      simpa only [hs i,hf i] using hdist.trans (hlen i)
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne source
  obtain ⟨P,hs,hf,hp,hlen,hc⟩ := hpaths v hv
  have hdeg := source_paths_le_degree P source hs (fun i => by rw [hf i]; exact hv) hp hc
  simp only [Fintype.card_fin] at hdeg
  have hkbound := (ceilDiv_le_iff_le_mul htau).mp (le_refl (k ⌈/⌉ tau))
  have hkdegree : k ≤ (G.degree source)*tau := by
    have hm := Nat.mul_le_mul_left tau hdeg
    nlinarith
  have hdegree : 0 < G.degree source := hG.preconnected.degree_pos_of_nontrivial source
  have hinitial : k ⌈/⌉ G.degree source ≤ tau :=
    (ceilDiv_le_iff_le_mul hdegree).mpr hkdegree
  exact max_le hR hinitial

theorem simple_path_length_bound {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    p.length ≤ Fintype.card V-1 := by
  have hh : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup,p.length_support] at hh
  omega

theorem terminal_packing_above (G : SimpleGraph V) (hG : G.Connected) (source : V)
    (k tau : ℕ) (hk : 0 < k) (htau : 0 < tau) (hn : 2 ≤ Fintype.card V)
    (hpacking : TerminalPacking G source k tau) :
    (GraphData.context G hG source k hk hn).PackingAbove tau := by
  let C := GraphData.context G hG source k hk hn
  intro j hj W
  obtain ⟨M,P,hp,hlen,hc,hmany,hdiff,hvertices⟩ := hpacking W.val W.property
  refine ⟨M,P,hp,?_,hc,?_,hdiff,hvertices⟩
  · intro i
    have hsimple := simple_path_length_bound (P.walk i) (hp i)
    have hlong := hlen i
    change (P.walk i).length ≤ 4*min (C.guess j) (Fintype.card V-1)
    by_cases hh : C.guess j ≤ Fintype.card V-1
    · rw [Nat.min_eq_left hh]
      have hhj : tau ≤ C.guess j := hj
      omega
    · rw [Nat.min_eq_right (by omega)]
      omega
  · intro v
    have hm := hmany v.val v.property.1 v.property.2
    change k ⌈/⌉ C.guess j ≤ P.incidentCount v.val
    have hg : 0 < C.guess j := C.data.guess_pos (C.initial_le_guess j)
    have hkbound := (ceilDiv_le_iff_le_mul htau).mp (le_refl (k ⌈/⌉ tau))
    have htarget : k ≤ C.guess j*(k ⌈/⌉ tau) :=
      hkbound.trans (Nat.mul_le_mul_right _ hj)
    exact ((ceilDiv_le_iff_le_mul hg).mpr htarget).trans hm

end
end Congest.ReferenceReduction
