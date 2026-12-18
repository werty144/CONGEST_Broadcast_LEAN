import Congest.PrefixStructure

namespace Congest.PrefixSystem.System.State.Regular

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable {P : Congest.PrefixSystem.System I A} {state : P.State}
variable (R : state.Regular P)

include R

/-- If the second intersection lies on the receiver of the first one,
shortening that receiver makes the second intersection a valid new
endpoint witness. Thus this configuration is impossible at a minimum. -/
theorem second_not_on_receiver
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i : I} {b : A} (hi : i ∈ state.live)
    (hb : P.IsSecond state.live state.ends i (R.mark i) b) :
    b ∉ P.support state.ends (R.next i) := by
  intro hbnext
  let j := R.next i
  have hj : j ∈ state.live := R.next_bij.1 hi
  have hji : j ≠ i := R.next_ne i hi
  have hne : b ≠ (state.ends j).val := by
    rw [R.next_end i hi]
    exact Ne.symm hb.2.2.1
  let new := P.cutOne state.ends j b hbnext
  have hshort : P.Shortens state.ends new := P.cutOne_shortens _ _ _ _
  have hkeep : ∀ l ∉ state.live, new l = state.ends l := by
    intro l hl
    apply P.cutOne_ne state.ends j b hbnext
    intro heq
    subst l
    exact hl hj
  have hnotretained : R.mark i ∉ P.support new j := by
    intro ha
    have hle := ((P.mem_cutOne_same state.ends j b hbnext (R.mark i)).mp ha).2
    have hback := ((P.mem_support state.ends j b).mp hbnext).2
    have heq : b = (state.ends j).val := P.rank_injective j
      (P.support_subset state.ends j hbnext) (state.ends j).property (by
        rw [R.next_end i hi] at hback ⊢
        exact le_antisymm hback hle)
    exact hne heq
  have hgone : ¬P.Shared state.live new i (R.mark i) := by
    rintro ⟨_,l,hl,hli,hal⟩
    rcases R.marker_owners hmin hi hl (P.support_mono hshort l hal) with heq | heq
    · exact hli heq
    · exact hnotretained (by simpa only [j,heq] using hal)
  have hshared : P.Shared state.live new i b := by
    refine ⟨?_,j,hj,hji,?_⟩
    · have heq := P.cutOne_ne state.ends j b hbnext (Ne.symm hji)
      simpa only [new,System.support,heq] using hb.2.1.1
    · simpa only [new,P.cutOne_same] using P.endpoint_mem new j
  have hnewfirst : P.IsFirst state.live new i b :=
    P.second_becomes_first (Finset.Subset.refl _) hshort hb hgone hshared
  have hbshared : P.Shared state.live state.ends j b :=
    ⟨hbnext,i,hi,Ne.symm hji,hb.2.1.1⟩
  have hwitness : P.Witnessed (P.boundaries state.ends state.components) state.live new := by
    apply P.witnessed_shortens state.witnessed (Finset.Subset.refl _)
      (Finset.Subset.refl _) hshort
    · intro l _ a ha
      exact P.first_mem_cutOne state.live state.ends j b hbshared ha
    · intro l hl m hm hmnot
      exact False.elim (hmnot hm)
    · intro l hl hchanged
      have hlj : l = j := by
        by_contra hlj
        exact hchanged (congrArg Subtype.val
          (P.cutOne_ne state.ends j b hbnext hlj))
      subst l
      refine Or.inr (Or.inr ⟨i,hi,Ne.symm hji,?_⟩)
      simpa only [new,P.cutOne_same] using hnewfirst
  let other := state.reconfigure P new hshort hkeep hwitness
  have hlt : other.measure P < state.measure P :=
    Nat.add_lt_add_left (P.cutOne_lengthSum_lt state.ends j b hbnext hne) state.live.card
  exact (not_lt_of_ge (hmin other)) hlt

theorem second_ne_other_endpoint
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i j : I} {b : A} (hi : i ∈ state.live) (hj : j ∈ state.live) (hji : j ≠ i)
    (hb : P.IsSecond state.live state.ends i (R.mark i) b) :
    b ≠ (state.ends j).val := by
  intro heq
  obtain ⟨l,hl,hlj⟩ := R.next_bij.2.2 hj
  have hmark : R.mark l = b := by
    rw [←R.next_end l hl,hlj,←heq]
  have hmem : R.mark l ∈ P.support state.ends i := hmark.symm ▸ hb.2.1.1
  rcases R.marker_owners hmin hl hi hmem with hil | hil
  · subst l
    exact hb.2.2.1 hmark
  · exact hji (hil.trans hlj).symm

theorem avoids_all_finished (hB : state.NoBoundaryMarker P)
    {i : I} (hi : i ∈ state.live) {a : A} (ha : a ∈ P.support state.ends i) :
    a ∉ P.finishedSupport state.ends state.components := by
  intro hfinished
  obtain ⟨heq,hboundary⟩ := state.avoids i hi a ha hfinished
  obtain ⟨j,hj,hji⟩ := R.next_bij.2.2 hi
  have hend : (state.ends i).val = R.mark j := hji ▸ R.next_end j hj
  have hmark : R.mark j ∈ P.boundaries state.ends state.components :=
    (heq.trans hend) ▸ hboundary
  exact state.marker_fresh P hB hj (Or.inl (R.first j hj)) hmark

/-- A prefix whose second shared point is its endpoint has exactly two
shared points. -/
theorem two_shared_points {i : I} {b a : A}
    (hb : P.IsSecond state.live state.ends i (R.mark i) b)
    (hend : b = (state.ends i).val) (ha : P.Shared state.live state.ends i a) :
    a = R.mark i ∨ a = (state.ends i).val := by
  by_cases hfirst : a = R.mark i
  · exact Or.inl hfirst
  · right
    apply P.rank_injective i (P.support_subset state.ends i ha.1) (state.ends i).property
    exact le_antisymm ((P.mem_support state.ends i a).mp ha.1).2
      (hend ▸ hb.2.2.2 a ha hfirst)

structure SecondData where
  point : I → A
  second : ∀ i ∈ state.live, P.IsSecond state.live state.ends i (R.mark i) (point i)
  other : I → I
  other_mem : ∀ i ∈ state.live, other i ∈ state.live
  other_ne : ∀ i ∈ state.live, other i ≠ i
  other_point : ∀ i ∈ state.live, point i ∈ P.support state.ends (other i)
  other_not_next : ∀ i ∈ state.live, other i ≠ R.next i
  other_internal : ∀ i ∈ state.live, point i ≠ (state.ends (other i)).val

noncomputable def secondData
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P) : R.SecondData := by
  classical
  let point : I → A := fun i => if hi : i ∈ state.live then
    (R.exists_second hi).choose else R.mark i
  have hsecond (i : I) (hi : i ∈ state.live) :
      P.IsSecond state.live state.ends i (R.mark i) (point i) := by
    simpa only [point,dif_pos hi] using (R.exists_second hi).choose_spec
  have hex (i : I) (hi : i ∈ state.live) :
      ∃ j ∈ state.live, j ≠ i ∧ point i ∈ P.support state.ends j :=
    (hsecond i hi).2.1.2
  let other : I → I := fun i => if hi : i ∈ state.live then (hex i hi).choose else i
  have hother (i : I) (hi : i ∈ state.live) :
      other i ∈ state.live ∧ other i ≠ i ∧ point i ∈ P.support state.ends (other i) := by
    simpa only [other,dif_pos hi] using (hex i hi).choose_spec
  refine ⟨point,hsecond,other,fun i hi => (hother i hi).1,
    fun i hi => (hother i hi).2.1,fun i hi => (hother i hi).2.2,?_,?_⟩
  · intro i hi heq
    exact R.second_not_on_receiver hmin hi (hsecond i hi) (heq ▸ (hother i hi).2.2)
  · intro i hi
    exact R.second_ne_other_endpoint hmin hi (hother i hi).1
      (hother i hi).2.1 (hsecond i hi)

end Congest.PrefixSystem.System.State.Regular
