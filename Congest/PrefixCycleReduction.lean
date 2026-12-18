import Congest.PrefixCycleData
import Congest.PrefixSimultaneous
import Congest.PrefixRegularCycle

namespace Congest.PrefixSystem.System.State.Regular.ReceiverCycle

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable {P : Congest.PrefixSystem.System I A} {state : P.State}
variable {R : state.Regular P} {D : R.SecondData}
variable (C : R.ReceiverCycle D)

include C

/-- A proposed cut obstructs a needed second point precisely when it
cuts a participating donor at that donor's first intersection. -/
def Bad (i : I) : Prop := R.next i ∈ C.members ∧ C.cut i = R.mark i

theorem no_bad_step
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hgood : ∀ i ∈ C.members, ¬C.Bad i) :
    ∃ other : P.State, other.measure P < state.measure P := by
  apply R.simultaneous_second_step hmin C.shortened C.shortens C.keeps_finished
  · obtain ⟨i,hi⟩ := C.nonempty
    exact ⟨i,C.strict hi⟩
  · intro i hi a ha
    exact C.retains_first ha
  · intro j hj hchanged
    have hjS : j ∈ C.members := by
      by_contra hnot
      exact hchanged (congrArg Subtype.val (C.shortened_of_not_mem hnot))
    have hd := C.donor_mem j hjS
    have hreceiver : R.next (C.donor j) ∈ C.members := by
      rw [C.next_donor j hjS]
      exact C.previous_mem j hjS
    refine ⟨C.donor j,hd,C.donor_ne hjS,?_,?_,?_⟩
    · rw [C.shortened_of_mem hjS]
      exact D.second _ hd
    · rw [←R.next_end _ hd]
      exact C.removes_endpoint hreceiver
    · rw [C.shortened_of_mem hjS]
      by_cases hdS : C.donor j ∈ C.members
      · apply (P.mem_support C.shortened (C.donor j) (C.cut j)).mpr
        refine ⟨P.support_subset state.ends _ (D.second _ hd).2.1.1,?_⟩
        rw [C.shortened_of_mem hdS]
        apply (D.second _ hd).2.2.2 (C.cut (C.donor j)) (C.cut_shared hdS)
        intro heq
        exact hgood _ hdS ⟨hreceiver,heq⟩
      · simpa only [System.support,C.shortened_of_not_mem hdS,cut] using
          (D.second _ hd).2.1.1

theorem exists_bad
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P) :
    ∃ i ∈ C.members, C.Bad i := by
  classical
  by_contra hno
  have hgood : ∀ i ∈ C.members, ¬C.Bad i := by
    intro i hi hbad
    exact hno ⟨i,hi,hbad⟩
  obtain ⟨other,hlt⟩ := C.no_bad_step hmin hgood
  exact (not_lt_of_ge (hmin other)) hlt

theorem bad_donor
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i : I} (hi : i ∈ C.members) (hbad : C.Bad i) :
    C.donor i = R.next i := by
  have hmem : R.mark i ∈ P.support state.ends (C.donor i) := by
    rw [←hbad.2]
    exact (D.second _ (C.donor_mem i hi)).2.1.1
  rcases R.marker_owners hmin (C.subset hi) (C.donor_mem i hi) hmem with h | h
  · exact False.elim (C.donor_ne hi h)
  · exact h

theorem bad_next_square
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i : I} (hi : i ∈ C.members) (hbad : C.Bad i) :
    R.next (R.next i) = C.previous i := by
  rw [←C.bad_donor hmin hi hbad]
  exact C.next_donor i hi

theorem bad_next_second_end
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i : I} (hi : i ∈ C.members) (hbad : C.Bad i) :
    D.point (R.next i) = (state.ends (R.next i)).val := by
  rw [R.next_end i (C.subset hi)]
  rw [←C.bad_donor hmin hi hbad]
  exact hbad.2

theorem bad_next
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i : I} (hi : i ∈ C.members) (hbad : C.Bad i) : C.Bad (R.next i) := by
  refine ⟨?_,?_⟩
  · rw [C.bad_next_square hmin hi hbad]
    exact C.previous_mem i hi
  · have htwo := R.two_shared_points (D.second _ (C.subset hbad.1))
      (C.bad_next_second_end hmin hi hbad) (C.cut_shared hbad.1)
    exact htwo.resolve_right (C.cut_internal hbad.1)

theorem bad_previous
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i : I} (hi : i ∈ C.members) (hbad : C.Bad i) : C.Bad (C.previous i) := by
  have hnext := C.bad_next hmin hi hbad
  have hnextnext := C.bad_next hmin hbad.1 hnext
  rwa [C.bad_next_square hmin hi hbad] at hnextnext

theorem all_bad
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P) :
    ∀ i ∈ C.members, C.Bad i := by
  classical
  obtain ⟨b,hb,hbad⟩ := C.exists_bad hmin
  intro i hi
  by_contra hgood
  let good := C.members.filter fun j => ¬C.Bad j
  have hgoodne : good.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hgood⟩⟩
  have hclosed : ∀ j ∈ good, C.advance j ∈ good := by
    intro j hj
    obtain ⟨hjS,hjgood⟩ := Finset.mem_filter.mp hj
    have hfS : C.advance j ∈ C.members := C.advance_bij.1 hjS
    refine Finset.mem_filter.mpr ⟨hfS,?_⟩
    intro hfBad
    have hprev := C.bad_previous hmin hfS hfBad
    rw [C.previous_advance j hjS] at hprev
    exact hjgood hprev
  have heq : good = C.members := C.minimal good hgoodne (Finset.filter_subset _ _) hclosed
  have hbGood : b ∈ good := heq.symm ▸ hb
  exact (Finset.mem_filter.mp hbGood).2 hbad

theorem cycle_step
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hB : state.NoBoundaryMarker P) :
    ∃ other : P.State, other.measure P < state.measure P := by
  have hbad := C.all_bad hmin
  have hnext : Set.MapsTo R.next (C.members : Set I) (C.members : Set I) :=
    fun i hi => (hbad i hi).1
  have hsurj : Set.SurjOn R.next (C.members : Set I) (C.members : Set I) :=
    Finset.surjOn_of_injOn_of_card_le R.next hnext
      (fun i hi j hj heq => R.next_bij.2.1 (C.subset hi) (C.subset hj) heq) le_rfl
  have hsecondEnd : ∀ i ∈ C.members, D.point i = (state.ends i).val := by
    intro i hi
    obtain ⟨j,hj,hji⟩ := hsurj hi
    subst i
    exact C.bad_next_second_end hmin hj (hbad j hj)
  apply R.finish_two_point_cycle hmin hB C.members C.nonempty C.subset hnext
  intro i hi a ha
  exact R.two_shared_points (D.second i (C.subset hi)) (hsecondEnd i hi) ha

end Congest.PrefixSystem.System.State.Regular.ReceiverCycle
