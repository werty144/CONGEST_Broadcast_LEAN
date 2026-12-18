import Congest.PrefixState

namespace Congest.PrefixSystem.System

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable (P : Congest.PrefixSystem.System I A)

namespace State

/-- Add a new completed component, disjoint from all previously completed
components, after shortening only live prefixes. -/
noncomputable def finishFresh (state : P.State) (new : P.PrefixEnd)
    (hshort : P.Shortens state.ends new)
    (hkeep : ∀ i ∉ state.live, new i = state.ends i)
    (component : Component I A) (hvalid : component.Valid P new)
    (hsub : component.indices ⊆ state.live)
    (hsep : ∀ c ∈ state.components,
      Disjoint (component.support P new) (c.support P new))
    (hwitness : P.Witnessed (P.boundaries new (insert component state.components))
      (state.live \ component.indices) new)
    (havoid : P.AvoidsFinished (P.finishedSupport new (insert component state.components))
      (P.boundaries new (insert component state.components))
      (state.live \ component.indices) new) : P.State := by
  have hcomp (c : Component I A) (hc : c ∈ state.components) :
      ∀ i ∈ c.indices, new i = state.ends i :=
    fun i hi => hkeep i (state.not_live_of_component P hc hi)
  refine ⟨new,state.live \ component.indices,insert component state.components,?_,?_,?_,hwitness,havoid⟩
  · unfold covered
    rw [Finset.biUnion_insert]
    change component.indices ∪ P.covered state.components = _
    rw [state.cover]
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
    tauto
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hvalid
    · exact c.valid_congr P (hcomp c hc) (state.valid c hc)
  · intro c hc d hd hne
    by_cases hceq : c = component
    · subst c
      exact hsep d ((Finset.mem_insert.mp hd).resolve_left (Ne.symm hne))
    · have hcOld : c ∈ state.components := (Finset.mem_insert.mp hc).resolve_left hceq
      by_cases hdeq : d = component
      · subst d
        exact (hsep c hcOld).symm
      · have hdOld : d ∈ state.components := (Finset.mem_insert.mp hd).resolve_left hdeq
        rw [c.support_congr P (hcomp c hcOld),d.support_congr P (hcomp d hdOld)]
        exact state.separated hcOld hdOld hne

theorem finishFresh_measure_lt (state : P.State) (new : P.PrefixEnd)
    (hshort : P.Shortens state.ends new)
    (hkeep : ∀ i ∉ state.live, new i = state.ends i)
    (component : Component I A) (hvalid : component.Valid P new)
    (hsub : component.indices ⊆ state.live)
    (hsep : ∀ c ∈ state.components,
      Disjoint (component.support P new) (c.support P new))
    (hwitness : P.Witnessed (P.boundaries new (insert component state.components))
      (state.live \ component.indices) new)
    (havoid : P.AvoidsFinished (P.finishedSupport new (insert component state.components))
      (P.boundaries new (insert component state.components))
      (state.live \ component.indices) new) :
    (state.finishFresh P new hshort hkeep component hvalid hsub hsep hwitness havoid).measure P <
      state.measure P := by
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hpos : 0 < component.indices.card :=
    Finset.card_pos.mpr (component.indices_nonempty P new hvalid)
  have hlen := P.lengthSum_mono hshort
  change (state.live \ component.indices).card + P.lengthSum new <
    state.live.card + P.lengthSum state.ends
  omega

theorem cutAll_old_components (state : P.State) (a : A)
    (c : Component I A) (hc : c ∈ state.components) :
    ∀ i ∈ c.indices, P.cutAll state.live state.ends a i = state.ends i := by
  intro i hi
  exact P.cutAll_of_not_live state.live state.ends a
    (state.not_live_of_component P hc hi)

theorem cutAll_boundaries (state : P.State) (a : A) :
    P.boundaries (P.cutAll state.live state.ends a) state.components =
      P.boundaries state.ends state.components := by
  unfold boundaries
  apply Finset.biUnion_congr rfl
  intro c hc
  exact c.boundary_congr P (state.cutAll_old_components P a c hc)

theorem cutAll_finishedSupport (state : P.State) (a : A) :
    P.finishedSupport (P.cutAll state.live state.ends a) state.components =
      P.finishedSupport state.ends state.components := by
  unfold finishedSupport
  apply Finset.biUnion_congr rfl
  intro c hc
  exact c.support_congr P (state.cutAll_old_components P a c hc)

/-- Finishing a nonempty set of prefixes marked at one fresh boundary
point. The component itself may be a full singleton or a star. -/
theorem fresh_marked_component (state : P.State) (v : A)
    (hv : v ∉ P.boundaries state.ends state.components)
    (component : Component I A)
    (hsub : component.indices ⊆ state.live)
    (hmarker : ∀ i ∈ component.indices, P.Marker state.live state.ends i v)
    (hvalid : component.Valid P (P.cutAll state.live state.ends v))
    (hboundary : component.boundary P (P.cutAll state.live state.ends v) = {v}) :
    ∃ other : P.State, other.measure P < state.measure P := by
  classical
  let new := P.cutAll state.live state.ends v
  let F := component.indices
  let remaining := state.live \ F
  have hF : F.Nonempty := component.indices_nonempty P new hvalid
  have hshort : P.Shortens state.ends new := P.cutAll_shortens _ _ _
  have hkeep : ∀ i ∉ state.live, new i = state.ends i :=
    fun i hi => P.cutAll_of_not_live _ _ _ hi
  have hend (i : I) (hi : i ∈ F) : (new i).val = v :=
    P.cutAll_of_mem _ _ _ (hsub hi) (P.marker_mem (hmarker i hi))
  have hbound : P.boundaries new (insert component state.components) =
      insert v (P.boundaries state.ends state.components) := by
    unfold boundaries
    rw [Finset.biUnion_insert,hboundary]
    change {v} ∪ P.boundaries new state.components = _
    rw [state.cutAll_boundaries P v]
    simp [boundaries]
  have hprotected : P.finishedSupport new (insert component state.components) =
      component.support P new ∪ P.finishedSupport state.ends state.components := by
    unfold finishedSupport
    rw [Finset.biUnion_insert]
    change component.support P new ∪ P.finishedSupport new state.components = _
    rw [state.cutAll_finishedSupport P v]
    rfl
  have hsep : ∀ c ∈ state.components,
      Disjoint (component.support P new) (c.support P new) := by
    intro c hc
    apply Finset.disjoint_left.mpr
    intro a hac hca
    obtain ⟨i,hi,hai⟩ := (component.mem_support P new).mp hac
    have hia := P.support_mono hshort i hai
    have hcaOld : a ∈ c.support P state.ends := by
      rw [c.support_congr P (state.cutAll_old_components P v c hc)] at hca
      exact hca
    have hfin : a ∈ P.finishedSupport state.ends state.components :=
      Finset.mem_biUnion.mpr ⟨c,hc,hcaOld⟩
    have hav := P.avoidsFinished_shortens state.avoids (Finset.Subset.refl _) hshort
    obtain ⟨heq,hb⟩ := hav i (hsub hi) a hai hfin
    exact hv ((heq.trans (hend i hi)) ▸ hb)
  have hwitness : P.Witnessed (P.boundaries new (insert component state.components))
      remaining new := by
    rw [hbound]
    apply P.witnessed_shortens state.witnessed (Finset.subset_insert _ _)
      Finset.sdiff_subset hshort
    · intro j hj a ha
      have hjlive := (Finset.mem_sdiff.mp hj).1
      by_cases hvj : v ∈ P.support state.ends j
      · obtain ⟨i,hi⟩ := hF
        have hij : i ≠ j := by
          intro heq
          subst i
          exact (Finset.mem_sdiff.mp hj).2 hi
        have hshared : P.Shared state.live state.ends j v :=
          ⟨hvj,i,hsub hi,hij,P.marker_mem (hmarker i hi)⟩
        exact (P.cutAll_support_mem state.live state.ends v hjlive hvj a).mpr
          ⟨ha.1.1,ha.2 v hshared⟩
      · have heq := P.cutAll_of_not_mem state.live state.ends v hvj
        simpa only [new,System.support,heq] using ha.1.1
    · intro i hi j hj hjnot hji hfirst
      have hjF : j ∈ F := by
        by_contra hnot
        exact hjnot (Finset.mem_sdiff.mpr ⟨hj,hnot⟩)
      have heq := P.marker_first (hmarker j hjF) hfirst
      exact Finset.mem_insert.mpr (Or.inl heq)
    · intro i hi hchanged
      have hiLive := (Finset.mem_sdiff.mp hi).1
      by_cases hvi : v ∈ P.support state.ends i
      · exact Or.inl (by rw [P.cutAll_of_mem _ _ _ hiLive hvi]; exact Finset.mem_insert_self _ _)
      · exact False.elim (hchanged (congrArg Subtype.val
          (P.cutAll_of_not_mem state.live state.ends v hvi)))
  have havoid : P.AvoidsFinished (P.finishedSupport new (insert component state.components))
      (P.boundaries new (insert component state.components)) remaining new := by
    rw [hprotected,hbound]
    intro i hi a hai hfin
    have hiLive := (Finset.mem_sdiff.mp hi).1
    rcases Finset.mem_union.mp hfin with hnew | hold
    · obtain ⟨j,hj,haj⟩ := (component.mem_support P new).mp hnew
      have hij : i ≠ j := by
        intro heq
        subst j
        exact (Finset.mem_sdiff.mp hi).2 hj
      have hav : a=v := P.meet_marker_prefix hshort hiLive hij (hmarker j hj) (hend j hj) hai haj
      have hvi : v ∈ P.support state.ends i := hav ▸ P.support_mono hshort i hai
      refine ⟨?_,Finset.mem_insert.mpr (Or.inl hav)⟩
      exact hav.trans (P.cutAll_of_mem _ _ _ hiLive hvi).symm
    · obtain ⟨heq,hb⟩ := P.avoidsFinished_shortens state.avoids
        Finset.sdiff_subset hshort i hi a hai hold
      exact ⟨heq,Finset.mem_insert_of_mem hb⟩
  let other := state.finishFresh P new hshort hkeep component hvalid hsub hsep hwitness havoid
  exact ⟨other,state.finishFresh_measure_lt P new hshort hkeep component hvalid hsub hsep hwitness havoid⟩

end State
end Congest.PrefixSystem.System
