import Congest.TerminalProjectionRoutes
import Congest.TerminalProjectionSupport

namespace Congest.TerminalProjection

open scoped BigOperators
universe u v
variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {I : Type u} [DecidableEq I] {source : V} {T : ℕ}

namespace LiftData

variable (L : LiftData G I source T)

def toRoot (i : I) : G.Walk (L.origin i) source :=
  (L.segment i .root (L.root_mem i)).copy rfl (L.port_root i)

theorem toRoot_length (i : I) : (L.toRoot i).length ≤ T := by
  simpa only [toRoot, SimpleGraph.Walk.length_copy] using L.segment_length i .root (L.root_mem i)

theorem toRoot_support (ends : L.system.PrefixEnd) (i : I)
    (hend : (ends i).val = .root) (e : Sym2 V) (he : e ∈ (L.toRoot i).edges) :
    Atom.edge e ∈ L.system.support ends i := by
  have ha : Atom.root ∈ L.system.support ends i := by
    simpa only [hend] using L.system.endpoint_mem ends i
  apply L.segment_support ends i .root ha e
  simpa only [toRoot, SimpleGraph.Walk.edges_copy] using he

end LiftData

private def singleRoutes (L : LiftData G I source T) (ends : L.system.PrefixEnd) (j : I)
    (hc : (PrefixSystem.Component.single j).Valid L.system ends) :
    ComponentRoutes L ends (.single j) where
  finish _ := source
  walk i := L.toRoot i.val
  destination _ := Or.inl rfl
  distinct i := L.origin_ne i.val
  length i := (L.toRoot_length i.val).trans (by omega)
  support i e he := by
    have hij : i.val = j := Finset.mem_singleton.mp i.property
    have hend : (ends i.val).val = .root := by
      rw [hij]
      exact hc.trans (L.last_root j)
    exact Finset.mem_biUnion.mpr
      ⟨i.val, i.property, L.toRoot_support ends i.val hend e he⟩
  congestion e := by
    classical
    calc
      _ ≤ ∑ _i : (PrefixSystem.Component.single j : PrefixSystem.Component I (Atom I V)).indices,
          (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = 1 := by simp [PrefixSystem.Component.indices]
      _ ≤ 4 := by omega

private def rootStarRoutes (L : LiftData G I source T) (ends : L.system.PrefixEnd)
    (S : Finset I) (hc : (PrefixSystem.Component.star S Atom.root).Valid L.system ends) :
    ComponentRoutes L ends (.star S .root) where
  finish _ := source
  walk i := L.toRoot i.val
  destination _ := Or.inl rfl
  distinct i := L.origin_ne i.val
  length i := (L.toRoot_length i.val).trans (by omega)
  support i e he := Finset.mem_biUnion.mpr
    ⟨i.val, i.property, L.toRoot_support ends i.val (hc.2.1 i.val i.property) e he⟩
  congestion e := by
    classical
    calc
      _ ≤ ∑ i : S, if Atom.edge e ∈ L.system.support ends i.val then (1 : ℕ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases he : e ∈ (L.toRoot i.val).edges
        · have ha := L.toRoot_support ends i.val (hc.2.1 i.val i.property) e he
          simp [he, ha]
        · simp [he]
      _ ≤ 1 := star_support_count L.system ends S .root (.edge e) hc (by intro h; cases h)
      _ ≤ 4 := by omega

private theorem pair_route_count {K : Type*} [Fintype K] (mate : Equiv.Perm K)
    (used support : K → Prop) [DecidablePred used] [DecidablePred support]
    (h : ∀ i, used i → support i ∨ support (mate i)) :
    (∑ i, if used i then (1 : ℕ) else 0) ≤
      2 * (∑ i, if support i then (1 : ℕ) else 0) := by
  classical
  calc
    _ ≤ ∑ i, ((if support i then (1 : ℕ) else 0) +
        (if support (mate i) then (1 : ℕ) else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hu : used i
      · rcases h i hu with hs | hs <;> simp [hu, hs]
      · simp [hu]
    _ = (∑ i, if support i then (1 : ℕ) else 0) +
        (∑ i, if support (mate i) then (1 : ℕ) else 0) := Finset.sum_add_distrib
    _ = 2 * (∑ i, if support i then (1 : ℕ) else 0) := by
      rw [Equiv.sum_comp mate (fun i => if support i then (1 : ℕ) else 0)]
      omega

private theorem side_changes {x y a b : V} (ha : a = x ∨ a = y)
    (hb : b = x ∨ b = y) (hne : a ≠ b) : decide (a = x) ≠ decide (b = x) := by
  by_cases hax : a = x
  · have hbx : b ≠ x := fun hbx => hne (hax.trans hbx.symm)
    simp [hax, hbx]
  · have hay : a = y := ha.resolve_left hax
    have hbx : b = x := by
      rcases hb with h | h
      · exact h
      · exact False.elim (hne (hay.trans h.symm))
    simp [hax, hbx]

private theorem edgeStarRoutes (L : LiftData G I source T) (hT : 0 < T)
    (ends : L.system.PrefixEnd) (S : Finset I) (head : Sym2 V)
    (hc : (PrefixSystem.Component.star S (.edge head)).Valid L.system ends) :
    Nonempty (ComponentRoutes L ends (.star S (.edge head))) := by
  classical
  induction head using Sym2.ind with
  | h x y =>
    let a : Atom I V := .edge s(x, y)
    have ha (i : S) : a ∈ L.system.support ends i.val := by
      simpa only [hc.2.1 i.val i.property] using L.system.endpoint_mem ends i.val
    let color (i : S) : Bool := decide (L.port i.val a = x)
    obtain ⟨mate, hfixed, hchanges⟩ := exists_two_color_cycle (I := S) (by simpa using hc.1) color
    let seg (i : S) := L.segment i.val a (L.system.support_subset ends i.val (ha i))
    let cross (i : S) : L.port i.val a = L.port (mate i).val a ∨
        G.Adj (L.port i.val a) (L.port (mate i).val a) :=
      same_or_adj_of_edge (L.edge_valid i.val s(x,y) (L.system.support_subset ends i.val (ha i)))
        (L.port_edge i.val s(x,y) (L.system.support_subset ends i.val (ha i)))
        (L.port_edge (mate i).val s(x,y) (L.system.support_subset ends (mate i).val (ha (mate i))))
    let w (i : S) := join (seg i) (seg (mate i)) (cross i)
    have htrace (i : S) (e : Sym2 V) (he : e ∈ (w i).edges) :
        Atom.edge e ∈ L.system.support ends i.val ∨
          Atom.edge e ∈ L.system.support ends (mate i).val :=
      L.join_support ends i.val (mate i).val s(x,y) (ha i) (ha (mate i)) e he
    have hhead (i : S) (he : s(x,y) ∈ (w i).edges) : color i ≠ color (mate i) := by
      rcases join_edges (seg i) (seg (mate i)) (cross i) s(x,y) he with h | h | ⟨hne, _⟩
      · exact False.elim (L.segment_not_join_edge i.val s(x,y) _ h)
      · exact False.elim (L.segment_not_join_edge (mate i).val s(x,y) _ h)
      · exact side_changes
          (Sym2.mem_iff.mp (L.port_edge i.val s(x,y) (L.system.support_subset ends i.val (ha i))))
          (Sym2.mem_iff.mp (L.port_edge (mate i).val s(x,y)
            (L.system.support_subset ends (mate i).val (ha (mate i))))) hne
    refine ⟨{
      finish := fun i => L.origin (mate i).val
      walk := w
      destination := fun i => Or.inr ⟨(mate i).val, (mate i).property, rfl⟩
      distinct := ?_
      length := ?_
      support := ?_
      congestion := ?_
    }⟩
    · intro i
      apply L.shared_edge_distinct_origins i.val (mate i).val
        (fun h => hfixed i (Subtype.ext h.symm)) s(x,y)
      · exact L.system.support_subset ends i.val (ha i)
      · exact L.system.support_subset ends (mate i).val (ha (mate i))
    · intro i
      have hj := join_length (seg i) (seg (mate i)) (cross i)
      have hi := L.segment_length i.val a (L.system.support_subset ends i.val (ha i))
      have hm := L.segment_length (mate i).val a
        (L.system.support_subset ends (mate i).val (ha (mate i)))
      change (w i).length ≤ 4 * T
      change (w i).length ≤ (seg i).length + (seg (mate i)).length + 1 at hj
      change (seg i).length ≤ T at hi
      change (seg (mate i)).length ≤ T at hm
      omega
    · intro i e he
      rcases htrace i e he with hi | hm
      · exact Finset.mem_biUnion.mpr ⟨i.val, i.property, hi⟩
      · exact Finset.mem_biUnion.mpr ⟨(mate i).val, (mate i).property, hm⟩
    · intro e
      by_cases heq : e = s(x,y)
      · subst e
        have hsum : (∑ i : S, if s(x,y) ∈ (w i).edges then (1 : ℕ) else 0) ≤
            ∑ i : S, if color i ≠ color (mate i) then (1 : ℕ) else 0 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases he : s(x,y) ∈ (w i).edges
          · simp [he, hhead i he]
          · simp [he]
        have hcount : (∑ i : S, if color i ≠ color (mate i) then (1 : ℕ) else 0) ≤ 2 := by
          simpa only [Finset.card_filter] using hchanges
        exact (hsum.trans hcount).trans (by omega)
      · have hb := pair_route_count mate (fun i => e ∈ (w i).edges)
          (fun i => Atom.edge e ∈ L.system.support ends i.val) (fun i he => htrace i e he)
        dsimp only at hb
        have hc' := star_support_count L.system ends S (.edge s(x,y)) (.edge e) hc
          (fun h => heq (Atom.edge.inj h))
        change (∑ i : S, if e ∈ (w i).edges then (1 : ℕ) else 0) ≤ 4
        omega

private theorem cycle_join_is_edge (L : LiftData G I source T)
    (ends : L.system.PrefixEnd) (S : Finset I) (mate : I → I)
    (joinPoint : I → Atom I V)
    (hc : (PrefixSystem.Component.cycles S mate joinPoint).Valid L.system ends)
    (i : I) (hi : i ∈ S) : ∃ e, joinPoint i = Atom.edge e := by
  have hj := hc.2.2.2.1 i hi
  have hm : mate i ∈ S := hc.2.1.mapsTo hi
  have hfixed := hc.2.2.1 i hi
  cases ha : joinPoint i with
  | start j =>
    have hi' : Atom.start j ∈ L.system.vertices i := by
      rw [← ha]
      exact L.system.support_subset ends i hj.1
    have hm' : Atom.start j ∈ L.system.vertices (mate i) := by
      rw [← ha, ← hj.2.1]
      exact (ends (mate i)).property
    have h1 := L.start_private i j hi'
    have h2 := L.start_private (mate i) j hm'
    exact False.elim (hfixed (h2.symm.trans h1))
  | edge e => exact ⟨e, rfl⟩
  | root =>
    have hroot : Atom.root ∈ L.system.support ends i := by simpa only [ha] using hj.1
    have hle := ((L.system.mem_support ends i .root).mp hroot).2
    have hge := L.system.rank_le_last i (ends i).val (ends i).property
    rw [L.last_root] at hge
    have heq : (ends i).val = Atom.root := L.system.rank_injective i
      (ends i).property (L.root_mem i) (Nat.le_antisymm hge hle)
    exact False.elim (hj.2.2 (ha.trans heq.symm))

private theorem cycleRoutes (L : LiftData G I source T) (hT : 0 < T)
    (ends : L.system.PrefixEnd) (S : Finset I) (mate : I → I)
    (joinPoint : I → Atom I V)
    (hc : (PrefixSystem.Component.cycles S mate joinPoint).Valid L.system ends) :
    Nonempty (ComponentRoutes L ends (.cycles S mate joinPoint)) := by
  classical
  let perm : Equiv.Perm S := Set.BijOn.equiv mate hc.2.1
  have hperm (i : S) : (perm i).val = mate i.val := rfl
  have hex (i : S) := cycle_join_is_edge L ends S mate joinPoint hc i.val i.property
  choose edge hedge using hex
  have hi (i : S) : Atom.edge (edge i) ∈ L.system.support ends i.val := by
    rw [← hedge i]
    exact (hc.2.2.2.1 i.val i.property).1
  have hj (i : S) : Atom.edge (edge i) ∈ L.system.support ends (perm i).val := by
    have heq : (ends (perm i).val).val = Atom.edge (edge i) := by
      rw [hperm, (hc.2.2.2.1 i.val i.property).2.1, hedge]
    simpa only [heq] using L.system.endpoint_mem ends (perm i).val
  let left (i : S) := L.segment i.val (.edge (edge i))
    (L.system.support_subset ends i.val (hi i))
  let right (i : S) := L.segment (perm i).val (.edge (edge i))
    (L.system.support_subset ends (perm i).val (hj i))
  let cross (i : S) : L.port i.val (.edge (edge i)) = L.port (perm i).val (.edge (edge i)) ∨
      G.Adj (L.port i.val (.edge (edge i))) (L.port (perm i).val (.edge (edge i))) :=
    same_or_adj_of_edge (L.edge_valid i.val (edge i) (L.system.support_subset ends i.val (hi i)))
      (L.port_edge i.val (edge i) (L.system.support_subset ends i.val (hi i)))
      (L.port_edge (perm i).val (edge i) (L.system.support_subset ends (perm i).val (hj i)))
  let w (i : S) := join (left i) (right i) (cross i)
  have htrace (i : S) (e : Sym2 V) (he : e ∈ (w i).edges) :
      Atom.edge e ∈ L.system.support ends i.val ∨
        Atom.edge e ∈ L.system.support ends (perm i).val :=
    L.join_support ends i.val (perm i).val (edge i) (hi i) (hj i) e he
  refine ⟨{
    finish := fun i => L.origin (perm i).val
    walk := w
    destination := fun i => Or.inr ⟨(perm i).val, (perm i).property, rfl⟩
    distinct := ?_
    length := ?_
    support := ?_
    congestion := ?_
  }⟩
  · intro i
    apply L.shared_edge_distinct_origins i.val (perm i).val ?_ (edge i)
      (L.system.support_subset ends i.val (hi i))
      (L.system.support_subset ends (perm i).val (hj i))
    rw [hperm]
    exact Ne.symm (hc.2.2.1 i.val i.property)
  · intro i
    have hlen := join_length (left i) (right i) (cross i)
    have hl := L.segment_length i.val (.edge (edge i))
      (L.system.support_subset ends i.val (hi i))
    have hr := L.segment_length (perm i).val (.edge (edge i))
      (L.system.support_subset ends (perm i).val (hj i))
    change (w i).length ≤ (left i).length + (right i).length + 1 at hlen
    change (left i).length ≤ T at hl
    change (right i).length ≤ T at hr
    change (w i).length ≤ 4 * T
    omega
  · intro i e he
    rcases htrace i e he with hl | hr
    · exact Finset.mem_biUnion.mpr ⟨i.val, i.property, hl⟩
    · exact Finset.mem_biUnion.mpr ⟨(perm i).val, (perm i).property, hr⟩
  · intro e
    have hb := pair_route_count perm (fun i => e ∈ (w i).edges)
      (fun i => Atom.edge e ∈ L.system.support ends i.val) (fun i he => htrace i e he)
    dsimp only at hb
    have hs := cycle_support_count L.system ends S mate joinPoint (.edge e) hc
    change (∑ i : S, if e ∈ (w i).edges then (1 : ℕ) else 0) ≤ 4
    omega

/-- Every valid finished component has concrete graph routes, with
congestion at most four and one route leaving each input terminal copy. -/
theorem componentRoutes (L : LiftData G I source T) (hT : 0 < T)
    (ends : L.system.PrefixEnd) (c : PrefixSystem.Component I (Atom I V))
    (hc : c.Valid L.system ends) : Nonempty (ComponentRoutes L ends c) := by
  classical
  cases c with
  | single i => exact ⟨singleRoutes L ends i hc⟩
  | star S head =>
    cases head with
    | start j =>
      have hi (i : I) (hi : i ∈ S) : i = j := by
        have hmem : Atom.start j ∈ L.system.support ends i := by
          simpa only [hc.2.1 i hi] using L.system.endpoint_mem ends i
        exact (L.start_private i j (L.system.support_subset ends i hmem)).symm
      have hsmall : S.card ≤ 1 := Finset.card_le_one.mpr
        (fun i hi' k hk => (hi i hi').trans (hi k hk).symm)
      have hlarge := hc.1
      omega
    | edge e => exact edgeStarRoutes L hT ends S e hc
    | root => exact ⟨rootStarRoutes L ends S hc⟩
  | cycles S mate joinPoint => exact cycleRoutes L hT ends S mate joinPoint hc

end Congest.TerminalProjection
