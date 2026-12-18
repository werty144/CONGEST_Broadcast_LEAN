import Congest.PrefixFinish

namespace Congest.PrefixSystem.System

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable (P : Congest.PrefixSystem.System I A)

namespace State

def NoBoundaryMarker (state : P.State) : Prop :=
  ∀ i ∈ state.live, P.Marker state.live state.ends i (state.ends i).val →
    (state.ends i).val ∉ P.boundaries state.ends state.components

theorem boundaries_subset (state : P.State) :
    P.boundaries state.ends state.components ⊆
      P.finishedSupport state.ends state.components := by
  intro a ha
  obtain ⟨c,hc,hac⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨c,hc,
    c.boundary_subset_support P state.ends (state.valid c hc) hac⟩

theorem marker_fresh (state : P.State) (hB : state.NoBoundaryMarker P)
    {i : I} {a : A} (hi : i ∈ state.live)
    (ha : P.Marker state.live state.ends i a) :
    a ∉ P.boundaries state.ends state.components := by
  intro hb
  have heq := (state.avoids i hi a (P.marker_mem ha)
    (state.boundaries_subset P hb)).1
  exact hB i hi (heq ▸ ha) (heq ▸ hb)

theorem full_marker_step (state : P.State) (hB : state.NoBoundaryMarker P)
    {i : I} (hi : i ∈ state.live)
    (hmarker : P.Marker state.live state.ends i (state.ends i).val)
    (hfull : (state.ends i).val = P.last i) :
    ∃ other : P.State, other.measure P < state.measure P := by
  classical
  let a := (state.ends i).val
  have hend : (P.cutAll state.live state.ends a i).val = a :=
    P.cutAll_of_mem _ _ _ hi (P.endpoint_mem state.ends i)
  apply state.fresh_marked_component P a (state.marker_fresh P hB hi hmarker)
    (.single i)
  · simpa [Component.indices] using hi
  · intro j hj
    have hji : j = i := by simpa [Component.indices] using hj
    subst j
    exact hmarker
  · change (P.cutAll state.live state.ends a i).val = P.last i
    exact hend.trans hfull
  · change {(P.cutAll state.live state.ends a i).val} = {a}
    rw [hend]

theorem equal_marker_step (state : P.State) (hB : state.NoBoundaryMarker P)
    {i j : I} {a : A} (hi : i ∈ state.live) (hj : j ∈ state.live)
    (hij : i ≠ j) (hmi : P.Marker state.live state.ends i a)
    (hmj : P.Marker state.live state.ends j a) :
    ∃ other : P.State, other.measure P < state.measure P := by
  classical
  let F : Finset I := {i,j}
  have hsub : F ⊆ state.live := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hi
    · exact (Finset.mem_singleton.mp hl) ▸ hj
  have hm : ∀ l ∈ F, P.Marker state.live state.ends l a := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hmi
    · exact (Finset.mem_singleton.mp hl) ▸ hmj
  have hend (l : I) (hl : l ∈ F) :
      (P.cutAll state.live state.ends a l).val = a :=
    P.cutAll_of_mem _ _ _ (hsub hl) (P.marker_mem (hm l hl))
  apply state.fresh_marked_component P a (state.marker_fresh P hB hi hmi)
    (.star F a) hsub hm
  · refine ⟨?_,hend,?_⟩
    · simp [F,hij]
    · intro l hl m hmF hlm b hbl hbm
      exact P.meet_marker_prefix (P.cutAll_shortens _ _ _) (hsub hl) hlm
        (hm m hmF) (hend m hmF) hbl hbm
  · rfl

theorem markers_distinct (state : P.State)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hB : state.NoBoundaryMarker P)
    {i j : I} {a : A} (hi : i ∈ state.live) (hj : j ∈ state.live)
    (hmi : P.Marker state.live state.ends i a)
    (hmj : P.Marker state.live state.ends j a) : i = j := by
  by_contra hne
  obtain ⟨other,hlt⟩ := state.equal_marker_step P hB hi hj hne hmi hmj
  exact (not_lt_of_ge (hmin other)) hlt

theorem no_endpoint_marker (state : P.State)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hB : state.NoBoundaryMarker P) {i : I} (hi : i ∈ state.live) :
    ¬P.Marker state.live state.ends i (state.ends i).val := by
  intro hm
  rcases state.witnessed i hi with hb | hfull | ⟨j,hj,hji,hfirst⟩
  · exact hB i hi hm hb
  · obtain ⟨other,hlt⟩ := state.full_marker_step P hB hi hm hfull
    exact (not_lt_of_ge (hmin other)) hlt
  · exact hji (state.markers_distinct P hmin hB hj hi (Or.inl hfirst) hm)

theorem exists_internal_first (state : P.State)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hB : state.NoBoundaryMarker P) {i : I} (hi : i ∈ state.live) :
    ∃ a, P.IsFirst state.live state.ends i a ∧ a ≠ (state.ends i).val := by
  obtain ⟨a,ha⟩ := P.exists_marker state.live state.ends i
  have hne : a ≠ (state.ends i).val := by
    rintro rfl
    exact state.no_endpoint_marker P hmin hB hi ha
  rcases ha with hfirst | ⟨_,heq⟩
  · exact ⟨a,hfirst,hne⟩
  · exact False.elim (hne heq)

/-- At a minimum every first intersection is the endpoint of exactly one
other live prefix. These endpoint receivers form a permutation. -/
structure Regular (state : P.State) where
  mark : I → A
  first : ∀ i ∈ state.live, P.IsFirst state.live state.ends i (mark i)
  internal : ∀ i ∈ state.live, mark i ≠ (state.ends i).val
  mark_inj : Set.InjOn mark (state.live : Set I)
  next : I → I
  next_bij : Set.BijOn next (state.live : Set I) (state.live : Set I)
  next_ne : ∀ i ∈ state.live, next i ≠ i
  next_end : ∀ i ∈ state.live, (state.ends (next i)).val = mark i

noncomputable def regular (state : P.State)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hB : state.NoBoundaryMarker P) : state.Regular P := by
  classical
  let mark : I → A := fun i => if hi : i ∈ state.live then
    (state.exists_internal_first P hmin hB hi).choose else (state.ends i).val
  have hfirst (i : I) (hi : i ∈ state.live) :
      P.IsFirst state.live state.ends i (mark i) := by
    simpa only [mark,dif_pos hi] using
      (state.exists_internal_first P hmin hB hi).choose_spec.1
  have hinternal (i : I) (hi : i ∈ state.live) : mark i ≠ (state.ends i).val := by
    simpa only [mark,dif_pos hi] using
      (state.exists_internal_first P hmin hB hi).choose_spec.2
  have hmarkinj : Set.InjOn mark (state.live : Set I) := by
    intro i hi j hj heq
    exact state.markers_distinct P hmin hB hi hj (Or.inl (hfirst i hi))
      (Or.inl (heq ▸ hfirst j hj))
  have hex (i : I) (hi : i ∈ state.live) :
      ∃ j ∈ state.live, j ≠ i ∧ mark i ∈ P.support state.ends j :=
    (hfirst i hi).1.2
  let next : I → I := fun i => if hi : i ∈ state.live then (hex i hi).choose else i
  have hnext (i : I) (hi : i ∈ state.live) :
      next i ∈ state.live ∧ next i ≠ i ∧ mark i ∈ P.support state.ends (next i) := by
    simpa only [next,dif_pos hi] using (hex i hi).choose_spec
  have hend (i : I) (hi : i ∈ state.live) :
      (state.ends (next i)).val = mark i :=
    (state.marker_not_internal P hmin (hnext i hi).1 hi (Ne.symm (hnext i hi).2.1)
      (hnext i hi).2.2 (hfirst i hi)).symm
  have hmaps : Set.MapsTo next (state.live : Set I) (state.live : Set I) :=
    fun i hi => (hnext i hi).1
  have hinj : Set.InjOn next (state.live : Set I) := by
    intro i hi j hj heq
    apply hmarkinj hi hj
    rw [←hend i hi,←hend j hj,heq]
  exact ⟨mark,hfirst,hinternal,hmarkinj,next,
    ⟨hmaps,hinj,Finset.surjOn_of_injOn_of_card_le next hmaps hinj le_rfl⟩,
    fun i hi => (hnext i hi).2.1,hend⟩

namespace Regular

variable {P} {state : P.State} (R : state.Regular P)

include R

theorem end_inj : Set.InjOn (fun i => (state.ends i).val) (state.live : Set I) := by
  intro i hi j hj heq
  obtain ⟨l,hl,hli⟩ := R.next_bij.2.2 hi
  obtain ⟨m,hm,hmj⟩ := R.next_bij.2.2 hj
  have hlm : l = m := R.mark_inj hl hm (by
    rw [←R.next_end l hl,←R.next_end m hm,hli,hmj]
    exact heq)
  rw [←hli,←hmj,hlm]

theorem marker_owners
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i j : I} (hi : i ∈ state.live) (hj : j ∈ state.live)
    (hmem : R.mark i ∈ P.support state.ends j) : j = i ∨ j = R.next i := by
  by_cases hji : j = i
  · exact Or.inl hji
  · right
    apply R.end_inj hj (R.next_bij.1 hi)
    change (state.ends j).val = (state.ends (R.next i)).val
    rw [R.next_end i hi]
    exact (state.marker_not_internal P hmin hj hi (Ne.symm hji) hmem
      (R.first i hi)).symm

theorem endpoint_shared {i : I} (hi : i ∈ state.live) :
    P.Shared state.live state.ends i (state.ends i).val := by
  obtain ⟨j,hj,hji⟩ := R.next_bij.2.2 hi
  have hend : (state.ends i).val = R.mark j := hji ▸ R.next_end j hj
  refine ⟨P.endpoint_mem _ _,j,hj,?_,?_⟩
  · intro heq
    subst j
    exact R.next_ne i hi hji
  · rw [hend]
    exact (R.first j hj).1.1

theorem exists_second {i : I} (hi : i ∈ state.live) :
    ∃ b, P.IsSecond state.live state.ends i (R.mark i) b :=
  P.exists_second _ _ _ (R.first i hi)
    ⟨(state.ends i).val,R.endpoint_shared hi,Ne.symm (R.internal i hi)⟩

end Regular
end State
end Congest.PrefixSystem.System
