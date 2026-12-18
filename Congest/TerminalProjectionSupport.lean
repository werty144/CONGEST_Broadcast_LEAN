import Congest.TerminalProjectionDefs

namespace Congest.TerminalProjection

open scoped BigOperators
universe u v
variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {I : Type u} [DecidableEq I] {source : V} {T : ℕ}

namespace LiftData

variable (L : LiftData G I source T)

@[simp] theorem root_mem (i : I) : Atom.root ∈ L.system.vertices i := by
  simpa only [L.last_root] using L.system.last_mem i

theorem segment_support (ends : L.system.PrefixEnd) (i : I) (a : Atom I V)
    (ha : a ∈ L.system.support ends i) (e : Sym2 V)
    (he : e ∈ (L.segment i a (L.system.support_subset ends i ha)).edges) :
    Atom.edge e ∈ L.system.support ends i := by
  obtain ⟨hm, hr⟩ := L.segment_edges i a _ e he
  exact (L.system.mem_support ends i (.edge e)).mpr
    ⟨hm, (Nat.le_of_lt hr).trans ((L.system.mem_support ends i a).mp ha).2⟩

theorem segment_not_join_edge (i : I) (e : Sym2 V)
    (he : Atom.edge e ∈ L.system.vertices i) :
    e ∉ (L.segment i (.edge e) he).edges := by
  intro h
  have := (L.segment_edges i (.edge e) he e h).2
  exact (Nat.lt_irrefl _) this

theorem shared_edge_distinct_origins (i j : I) (hij : i ≠ j) (e : Sym2 V)
    (hi : Atom.edge e ∈ L.system.vertices i) (hj : Atom.edge e ∈ L.system.vertices j) :
    L.origin i ≠ L.origin j := fun h => L.edge_exclusive i j hij h e hi hj

/-- Joining at a shared atom uses only atoms in the two prefixes. -/
theorem join_support (ends : L.system.PrefixEnd) (i j : I) (a : Sym2 V)
    (hi : Atom.edge a ∈ L.system.support ends i)
    (hj : Atom.edge a ∈ L.system.support ends j) (e : Sym2 V)
    (he : e ∈ (join
      (L.segment i (.edge a) (L.system.support_subset ends i hi))
      (L.segment j (.edge a) (L.system.support_subset ends j hj))
      (same_or_adj_of_edge (L.edge_valid i a (L.system.support_subset ends i hi))
        (L.port_edge i a (L.system.support_subset ends i hi))
        (L.port_edge j a (L.system.support_subset ends j hj)))).edges) :
    Atom.edge e ∈ L.system.support ends i ∨ Atom.edge e ∈ L.system.support ends j := by
  rcases join_edges _ _ _ e he with h | h | ⟨hne, heq⟩
  · exact Or.inl (L.segment_support ends i (.edge a) hi e h)
  · exact Or.inr (L.segment_support ends j (.edge a) hj e h)
  · have haeq : a = s(L.port i (.edge a), L.port j (.edge a)) :=
      (Sym2.mem_and_mem_iff hne).mp
        ⟨L.port_edge i a (L.system.support_subset ends i hi),
          L.port_edge j a (L.system.support_subset ends j hj)⟩
    have : e = a := heq.trans haeq.symm
    simpa only [this] using Or.inl hi

end LiftData

section Counts

variable {A : Type*} [DecidableEq A]
variable (P : PrefixSystem.System I A) (ends : P.PrefixEnd)

/-- Away from its head, a star atom lies on at most one leg. -/
theorem star_support_count (S : Finset I) (head a : A)
    (hvalid : (PrefixSystem.Component.star S head).Valid P ends) (hne : a ≠ head) :
    (∑ i : S, if a ∈ P.support ends i.val then (1 : ℕ) else 0) ≤ 1 := by
  classical
  rw [← Finset.card_filter]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  apply Subtype.ext
  by_contra hij
  exact hne (hvalid.2.2 i.val i.property j.val j.property hij a
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

/-- Every atom of a cyclic component lies on at most two prefixes. -/
theorem cycle_support_count (S : Finset I) (mate : I → I) (joinPoint : I → A) (a : A)
    (hvalid : (PrefixSystem.Component.cycles S mate joinPoint).Valid P ends) :
    (∑ i : S, if a ∈ P.support ends i.val then (1 : ℕ) else 0) ≤ 2 := by
  classical
  let hit := Finset.univ.filter fun i : S => a ∈ P.support ends i.val
  change (∑ i : S, if a ∈ P.support ends i.val then (1 : ℕ) else 0) ≤ 2
  rw [← Finset.card_filter]
  change hit.card ≤ 2
  have hjoins := hvalid.2.2.2.1
  have hmeet := hvalid.2.2.2.2
  have hcover (i j : S) (hi : i ∈ hit) (hj : j ∈ hit)
      (hout : j.val = mate i.val) (ha : a = joinPoint i.val) :
      ∀ k ∈ hit, k = i ∨ k = j := by
    intro k hk
    by_cases hki : k = i
    · exact Or.inl hki
    · right
      have hik : i.val ≠ k.val := by
        intro h
        exact hki (Subtype.ext h.symm)
      have hrel := hmeet i.val i.property k.val k.property hik a
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
      rcases hrel with ⟨hkout, _⟩ | ⟨hkin, hak⟩
      · exact Subtype.ext (hkout.trans hout.symm)
      · have henda : (ends i.val).val = a := by
          rw [hkin, (hjoins k.val k.property).2.1]
          exact hak.symm
        exact False.elim ((hjoins i.val i.property).2.2 (ha.symm.trans henda.symm))
  by_cases hpair : ∃ i ∈ hit, ∃ j ∈ hit, i ≠ j
  · obtain ⟨i, hi, j, hj, hij⟩ := hpair
    have hijv : i.val ≠ j.val := by intro h; exact hij (Subtype.ext h)
    have hrel := hmeet i.val i.property j.val j.property hijv a
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hsub : hit ⊆ {i, j} := by
      intro k hk
      rcases hrel with ⟨hout, ha⟩ | ⟨hout, ha⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using hcover i j hi hj hout ha k hk
      · have hh := hcover j i hj hi hout ha k hk
        simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using hh
    calc
      _ ≤ ({i, j} : Finset S).card := Finset.card_le_card hsub
      _ ≤ 2 := by
        exact (Finset.card_insert_le _ _).trans (by simp)
  · have hsmall : hit.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      by_contra hij
      exact hpair ⟨i, hi, j, hj, hij⟩)
    omega

end Counts
end Congest.TerminalProjection
