import Congest.PrefixSecond
import Congest.PrefixFiniteCycle

namespace Congest.PrefixSystem.System.State.Regular

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable {P : Congest.PrefixSystem.System I A} {state : P.State}
variable {R : state.Regular P}

/-- A minimal cycle of second-intersection receivers. The donor of a
receiver is the prefix supplying its proposed new endpoint. -/
structure ReceiverCycle (D : R.SecondData) where
  members : Finset I
  nonempty : members.Nonempty
  subset : members ⊆ state.live
  advance : I → I
  advance_bij : Set.BijOn advance (members : Set I) (members : Set I)
  minimal : ∀ T : Finset I, T.Nonempty → T ⊆ members →
    (∀ i ∈ T, advance i ∈ T) → T = members
  previous : I → I
  previous_mem : ∀ i ∈ members, previous i ∈ members
  previous_advance : ∀ i ∈ members, previous (advance i) = i
  donor : I → I
  donor_mem : ∀ i ∈ members, donor i ∈ state.live
  next_donor : ∀ i ∈ members, R.next (donor i) = previous i
  other_donor : ∀ i ∈ members, D.other (donor i) = i

noncomputable def receiverCycle (D : R.SecondData) (hne : state.live.Nonempty) :
    R.ReceiverCycle D := by
  classical
  let prev : I → I := fun i => if hi : i ∈ state.live then
    (R.next_bij.2.2 hi).choose else i
  have hprev (i : I) (hi : i ∈ state.live) :
      prev i ∈ state.live ∧ R.next (prev i) = i := by
    simpa only [prev,dif_pos hi] using (R.next_bij.2.2 hi).choose_spec
  let advance : I → I := fun i => D.other (prev i)
  have hmap : ∀ i ∈ state.live, advance i ∈ state.live :=
    fun i hi => D.other_mem _ (hprev i hi).1
  let hex := exists_minimal_cycle state.live advance hne hmap
  let S := hex.choose
  have hSne := hex.choose_spec.1
  have hSsub := hex.choose_spec.2.1
  have hSbij := hex.choose_spec.2.2.1
  have hSmin := hex.choose_spec.2.2.2
  let previous : I → I := fun i => if hi : i ∈ S then (hSbij.2.2 hi).choose else i
  have hprevious (i : I) (hi : i ∈ S) :
      previous i ∈ S ∧ advance (previous i) = i := by
    simpa only [previous,dif_pos hi] using (hSbij.2.2 hi).choose_spec
  refine ⟨S,hSne,hSsub,advance,hSbij,hSmin,previous,
    fun i hi => (hprevious i hi).1,?_,fun i => prev (previous i),?_,?_,?_⟩
  · intro i hi
    exact hSbij.2.1 (hprevious _ (hSbij.1 hi)).1 hi (hprevious _ (hSbij.1 hi)).2
  · intro i hi
    exact (hprev _ (hSsub (hprevious i hi).1)).1
  · intro i hi
    exact (hprev _ (hSsub (hprevious i hi).1)).2
  · intro i hi
    exact (hprevious i hi).2

namespace ReceiverCycle

variable {D : R.SecondData} (C : R.ReceiverCycle D)

def cut (i : I) : A := D.point (C.donor i)

theorem donor_ne {i : I} (hi : i ∈ C.members) : C.donor i ≠ i := by
  have h := D.other_ne _ (C.donor_mem i hi)
  rw [C.other_donor i hi] at h
  exact Ne.symm h

theorem cut_mem {i : I} (hi : i ∈ C.members) :
    C.cut i ∈ P.support state.ends i := by
  have h := D.other_point _ (C.donor_mem i hi)
  rw [C.other_donor i hi] at h
  exact h

theorem cut_shared {i : I} (hi : i ∈ C.members) :
    P.Shared state.live state.ends i (C.cut i) :=
  ⟨C.cut_mem hi,C.donor i,C.donor_mem i hi,C.donor_ne hi,
    (D.second _ (C.donor_mem i hi)).2.1.1⟩

theorem cut_internal {i : I} (hi : i ∈ C.members) :
    C.cut i ≠ (state.ends i).val := by
  have h := D.other_internal _ (C.donor_mem i hi)
  rw [C.other_donor i hi] at h
  exact h

noncomputable def shortened : P.PrefixEnd := fun i =>
  if hi : i ∈ C.members then ⟨C.cut i,P.support_subset state.ends i (C.cut_mem hi)⟩
  else state.ends i

theorem shortened_of_mem {i : I} (hi : i ∈ C.members) :
    (C.shortened i).val = C.cut i := by
  simp [shortened,hi]

theorem shortened_of_not_mem {i : I} (hi : i ∉ C.members) :
    C.shortened i = state.ends i := by
  simp [shortened,hi]

theorem shortens : P.Shortens state.ends C.shortened := by
  intro i
  by_cases hi : i ∈ C.members
  · rw [C.shortened_of_mem hi]
    exact ((P.mem_support state.ends i (C.cut i)).mp (C.cut_mem hi)).2
  · rw [C.shortened_of_not_mem hi]

theorem keeps_finished : ∀ i ∉ state.live, C.shortened i = state.ends i := by
  intro i hi
  apply C.shortened_of_not_mem
  exact fun h => hi (C.subset h)

theorem strict {i : I} (hi : i ∈ C.members) :
    P.rank i (C.shortened i).val < P.rank i (state.ends i).val := by
  have hle := C.shortens i
  have hne : P.rank i (C.shortened i).val ≠ P.rank i (state.ends i).val := by
    intro h
    apply C.cut_internal hi
    rw [←C.shortened_of_mem hi]
    exact P.rank_injective i (C.shortened i).property (state.ends i).property h
  omega

theorem retains_first {i : I} {a : A}
    (ha : P.IsFirst state.live state.ends i a) : a ∈ P.support C.shortened i := by
  by_cases hi : i ∈ C.members
  · apply (P.mem_support C.shortened i a).mpr
    refine ⟨P.support_subset state.ends i ha.1.1,?_⟩
    rw [C.shortened_of_mem hi]
    exact ha.2 (C.cut i) (C.cut_shared hi)
  · simpa only [System.support,C.shortened_of_not_mem hi] using ha.1.1

theorem removes_endpoint {i : I} (hi : i ∈ C.members) :
    (state.ends i).val ∉ P.support C.shortened i := by
  intro h
  have hle := ((P.mem_support C.shortened i _).mp h).2
  exact (not_le_of_gt (C.strict hi)) hle

end ReceiverCycle
end Congest.PrefixSystem.System.State.Regular
