import Congest.PrefixFinish

/-! Attaching an endpoint-marked live prefix to a completed boundary. -/

namespace Congest.PrefixSystem.System

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable (P : Congest.PrefixSystem.System I A)

namespace State

private theorem biUnion_split {B C : Type*} [DecidableEq B] [DecidableEq C]
    (S : Finset B) (c : B) (hc : c ∈ S) (f : B → Finset C) :
    S.biUnion f = f c ∪ (S.erase c).biUnion f := by
  calc
    S.biUnion f = (insert c (S.erase c)).biUnion f := by
      rw [Finset.insert_erase hc]
    _ = _ := Finset.biUnion_insert

theorem boundary_marker_step (state : P.State) (i : I)
    (hi : i ∈ state.live)
    (hmarker : P.Marker state.live state.ends i (state.ends i).val)
    (hboundary : (state.ends i).val ∈ P.boundaries state.ends state.components) :
    ∃ other : P.State, other.measure P < state.measure P := by
  classical
  let a := (state.ends i).val
  obtain ⟨c,hc,hac⟩ := Finset.mem_biUnion.mp hboundary
  have hcv := state.valid c hc
  have hcbound : c.boundary P state.ends = {a} := by
    cases c with
    | single j =>
      have heq : a = (state.ends j).val := Finset.mem_singleton.mp hac
      simp only [Component.boundary,heq]
    | star S head =>
      have heq : a = head := Finset.mem_singleton.mp hac
      simp only [Component.boundary,heq]
    | cycles S mate join => exact False.elim (Finset.not_mem_empty _ hac)
  have hcends : ∀ j ∈ c.indices, (state.ends j).val = a := by
    cases c with
    | single j =>
      intro l hl
      have hlj : l=j := Finset.mem_singleton.mp hl
      subst l
      exact (Finset.mem_singleton.mp hac).symm
    | star S head =>
      intro j hj
      exact (hcv.2.1 j hj).trans (Finset.mem_singleton.mp hac).symm
    | cycles S mate join => exact False.elim (Finset.not_mem_empty _ hac)
  have hcmeet : ∀ j ∈ c.indices, ∀ l ∈ c.indices, j ≠ l → ∀ b,
      b ∈ P.support state.ends j → b ∈ P.support state.ends l → b=a := by
    cases c with
    | single j =>
      intro l hl m hm hne
      exact False.elim (hne ((Finset.mem_singleton.mp hl).trans
        (Finset.mem_singleton.mp hm).symm))
    | star S head =>
      intro j hj l hl hne b hbj hbl
      exact (hcv.2.2 j hj l hl hne b hbj hbl).trans
        (Finset.mem_singleton.mp hac).symm
    | cycles S mate join => exact False.elim (Finset.not_mem_empty _ hac)
  have hini : i ∉ c.indices := by
    intro hic
    exact state.not_live_of_component P hc hic hi
  have haSupport : a ∈ c.support P state.ends :=
    c.boundary_subset_support P state.ends hcv hac
  have haFinished : a ∈ P.finishedSupport state.ends state.components :=
    Finset.mem_biUnion.mpr ⟨c,hc,haSupport⟩
  have hiMeet : ∀ j ∈ c.indices, ∀ b,
      b ∈ P.support state.ends i → b ∈ P.support state.ends j → b=a := by
    intro j hj b hbi hbj
    exact (state.avoids i hi b hbi
      (Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_biUnion.mpr ⟨j,hj,hbj⟩⟩)).1
  let added : Component I A := .star (insert i c.indices) a
  have hadded : added.Valid P state.ends := by
    refine ⟨?_,?_,?_⟩
    · have hn := Finset.card_pos.mpr (c.indices_nonempty P state.ends hcv)
      change 2 ≤ (insert i c.indices).card
      rw [Finset.card_insert_of_notMem hini]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rfl
      · exact hcends j hj
    · intro j hj l hl hne b hbj hbl
      rcases Finset.mem_insert.mp hj with hji | hjold
      · subst j
        exact hiMeet l ((Finset.mem_insert.mp hl).resolve_left (Ne.symm hne)) b hbj hbl
      · rcases Finset.mem_insert.mp hl with hli | hlold
        · subst l
          exact hiMeet j hjold b hbl hbj
        · exact hcmeet j hjold l hlold hne b hbj hbl
  have haddedSupport : added.support P state.ends =
      P.support state.ends i ∪ c.support P state.ends := by
    simp only [added,Component.support,Component.indices,Finset.biUnion_insert]
  have haddedBoundary : added.boundary P state.ends = c.boundary P state.ends := by
    exact hcbound.symm
  let components := insert added (state.components.erase c)
  have hcover : P.covered components = insert i (P.covered state.components) := by
    change components.biUnion Component.indices =
      insert i (state.components.biUnion Component.indices)
    rw [biUnion_split state.components c hc Component.indices]
    simp only [components,Finset.biUnion_insert,added,Component.indices,Finset.insert_union]
  have hbound : P.boundaries state.ends components =
      P.boundaries state.ends state.components := by
    change components.biUnion (Component.boundary P state.ends) =
      state.components.biUnion (Component.boundary P state.ends)
    rw [biUnion_split state.components c hc (Component.boundary P state.ends)]
    simp only [components,Finset.biUnion_insert,haddedBoundary]
  have hsupport : P.finishedSupport state.ends components =
      P.support state.ends i ∪ P.finishedSupport state.ends state.components := by
    change components.biUnion (Component.support P state.ends) =
      P.support state.ends i ∪ state.components.biUnion (Component.support P state.ends)
    rw [biUnion_split state.components c hc (Component.support P state.ends)]
    simp only [components,Finset.biUnion_insert,haddedSupport,Finset.union_assoc]
  have hsepAdded : ∀ d ∈ state.components.erase c,
      Disjoint (added.support P state.ends) (d.support P state.ends) := by
    intro d hd
    obtain ⟨hdc,hdold⟩ := Finset.mem_erase.mp hd
    have hold := state.separated hc hdold (Ne.symm hdc)
    rw [haddedSupport]
    apply Finset.disjoint_union_left.mpr
    refine ⟨?_,hold⟩
    apply Finset.disjoint_left.mpr
    intro b hbi hbd
    have heq : b=a := (state.avoids i hi b hbi
      (Finset.mem_biUnion.mpr ⟨d,hdold,hbd⟩)).1
    exact Finset.disjoint_left.mp hold (heq ▸ haSupport) hbd
  have hvalid : ∀ d ∈ components, d.Valid P state.ends := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hadded
    · exact state.valid d (Finset.mem_of_mem_erase hd)
  have hseparated : (components : Set (Component I A)).Pairwise fun c d =>
      Disjoint (c.support P state.ends) (d.support P state.ends) := by
    intro d hd e he hne
    by_cases hda : d=added
    · subst d
      exact hsepAdded e ((Finset.mem_insert.mp he).resolve_left (Ne.symm hne))
    · have hdold := (Finset.mem_insert.mp hd).resolve_left hda
      by_cases hea : e=added
      · subst e
        exact (hsepAdded d hdold).symm
      · exact state.separated (Finset.mem_of_mem_erase hdold)
          (Finset.mem_of_mem_erase ((Finset.mem_insert.mp he).resolve_left hea)) hne
  have hwitness : P.Witnessed (P.boundaries state.ends components)
      (state.live.erase i) state.ends := by
    rw [hbound]
    apply P.witnessed_shortens state.witnessed (Finset.Subset.refl _)
      (Finset.erase_subset _ _) (Shortens.refl P state.ends)
    · intro j hj b hb
      exact hb.1.1
    · intro j hj l hl hlnot hlj hfirst
      have hli : l=i := by
        by_contra hne
        exact hlnot (Finset.mem_erase.mpr ⟨hne,hl⟩)
      subst l
      have heq := P.marker_first hmarker hfirst
      exact heq ▸ hboundary
    · intro j hj hchanged
      exact False.elim (hchanged rfl)
  have havoid : P.AvoidsFinished (P.finishedSupport state.ends components)
      (P.boundaries state.ends components) (state.live.erase i) state.ends := by
    rw [hsupport,hbound]
    intro j hj b hbj hfinished
    obtain ⟨hji,hjold⟩ := Finset.mem_erase.mp hj
    rcases Finset.mem_union.mp hfinished with hbi | hbold
    · have heq : b=a := P.meet_marker_prefix (Shortens.refl P state.ends)
        hjold hji hmarker rfl hbj hbi
      have hav := state.avoids j hjold b hbj (heq ▸ haFinished)
      exact hav
    · exact state.avoids j hjold b hbj hbold
  have hcoverState : P.covered components = Finset.univ \ state.live.erase i := by
    rw [hcover,state.cover]
    ext j
    simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_univ,
      Finset.mem_erase,true_and]
    tauto
  let other : P.State :=
    ⟨state.ends,state.live.erase i,components,hcoverState,hvalid,hseparated,hwitness,havoid⟩
  refine ⟨other,?_⟩
  change (state.live.erase i).card + P.lengthSum state.ends <
    state.live.card + P.lengthSum state.ends
  exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hi) _

end State
end Congest.PrefixSystem.System
