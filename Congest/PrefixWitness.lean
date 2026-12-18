import Congest.PrefixSystem

/-!
# Endpoint witnesses under prefix shortening

The endpoint-witness invariant is the part of the finite decomposition
argument affected by simultaneous truncations.  Its preservation is proved
here before specializing to the individual reduction moves.
-/

namespace Congest.PrefixSystem.System

open scoped BigOperators

universe u v

variable {I : Type u} {A : Type v} [DecidableEq I] [DecidableEq A]
variable (P : Congest.PrefixSystem.System I A)

def Marker (live : Finset I) (endpoints : P.PrefixEnd) (i : I) (a : A) : Prop :=
  P.IsFirst live endpoints i a ∨
    ((∀ b, ¬P.Shared live endpoints i b) ∧ a = (endpoints i).val)

theorem exists_marker (live : Finset I) (endpoints : P.PrefixEnd) (i : I) :
    ∃ a, P.Marker live endpoints i a := by
  classical
  by_cases h : ∃ a, P.Shared live endpoints i a
  · obtain ⟨a,ha⟩ := P.exists_first live endpoints i h
    exact ⟨a,Or.inl ha⟩
  · exact ⟨(endpoints i).val,Or.inr ⟨by simpa only [not_exists] using h,rfl⟩⟩

theorem marker_mem {live : Finset I} {endpoints : P.PrefixEnd} {i : I} {a : A}
    (h : P.Marker live endpoints i a) : a ∈ P.support endpoints i := by
  rcases h with h | ⟨_,rfl⟩
  · exact h.1.1
  · exact P.endpoint_mem endpoints i

theorem marker_first {live : Finset I} {endpoints : P.PrefixEnd} {i : I} {a b : A}
    (h : P.Marker live endpoints i a) (hb : P.IsFirst live endpoints i b) : b = a := by
  rcases h with h | ⟨hno,_⟩
  · exact P.first_unique hb h
  · exact False.elim (hno b hb.1)

theorem marker_min {live : Finset I} {endpoints : P.PrefixEnd} {i : I} {a b : A}
    (h : P.Marker live endpoints i a) (hb : P.Shared live endpoints i b) :
    P.rank i a ≤ P.rank i b := by
  rcases h with h | ⟨hno,_⟩
  · exact h.2 b hb
  · exact False.elim (hno b hb)

/-- Two live prefixes meeting a marked prefix before its cut point can
meet only at that point. This is the separation fact used when a star or
full singleton is finished. -/
theorem meet_marker_prefix {live : Finset I} {old new : P.PrefixEnd}
    (hshort : P.Shortens old new) {i j : I} {a v : A}
    (hi : i ∈ live) (hij : i ≠ j) (hmarker : P.Marker live old j v)
    (hend : (new j).val = v)
    (hai : a ∈ P.support new i) (haj : a ∈ P.support new j) : a = v := by
  have hshared : P.Shared live old j a :=
    ⟨P.support_mono hshort j haj,i,hi,hij,P.support_mono hshort i hai⟩
  apply P.rank_injective j (P.support_subset new j haj)
    (P.support_subset old j (P.marker_mem hmarker))
  apply le_antisymm
  · simpa only [hend] using ((P.mem_support new j a).mp haj).2
  · exact P.marker_min hmarker hshared

def WitnessedAt (boundary : Finset A) (live : Finset I)
    (endpoints : P.PrefixEnd) (i : I) : Prop :=
  (endpoints i).val ∈ boundary ∨ (endpoints i).val = P.last i ∨
    ∃ j ∈ live, j ≠ i ∧ P.IsFirst live endpoints j (endpoints i).val

def Witnessed (boundary : Finset A) (live : Finset I)
    (endpoints : P.PrefixEnd) : Prop :=
  ∀ i ∈ live, P.WitnessedAt boundary live endpoints i

def AvoidsFinished (finished boundary : Finset A) (live : Finset I)
    (endpoints : P.PrefixEnd) : Prop :=
  ∀ i ∈ live, ∀ a ∈ P.support endpoints i, a ∈ finished →
    a = (endpoints i).val ∧ a ∈ boundary

theorem avoidsFinished_shortens {finished boundary : Finset A}
    {oldLive newLive : Finset I} {old new : P.PrefixEnd}
    (havoid : P.AvoidsFinished finished boundary oldLive old)
    (hlive : newLive ⊆ oldLive) (hshort : P.Shortens old new) :
    P.AvoidsFinished finished boundary newLive new := by
  intro i hi a ha hfinished
  obtain ⟨heq,hboundary⟩ := havoid i (hlive hi) a
    (P.support_mono hshort i ha) hfinished
  refine ⟨?_,hboundary⟩
  apply P.rank_injective i (P.support_subset new i ha) (new i).property
  apply le_antisymm
  · exact ((P.mem_support new i a).mp ha).2
  · simpa only [heq] using hshort i

/-- Untouched endpoints keep their old witnesses: shortening preserves
minimality whenever the witness point is retained. Newly finished witness
paths are handled by the stated boundary condition. -/
theorem witnessed_shortens {oldBoundary newBoundary : Finset A}
    {oldLive newLive : Finset I} {old new : P.PrefixEnd}
    (hwitness : P.Witnessed oldBoundary oldLive old)
    (hboundary : oldBoundary ⊆ newBoundary)
    (hlive : newLive ⊆ oldLive) (hshort : P.Shortens old new)
    (hretains : ∀ j ∈ newLive, ∀ a, P.IsFirst oldLive old j a →
      a ∈ P.support new j)
    (hfinished : ∀ i ∈ newLive, ∀ j ∈ oldLive, j ∉ newLive → j ≠ i →
      P.IsFirst oldLive old j (old i).val → (old i).val ∈ newBoundary)
    (hchanged : ∀ i ∈ newLive, (new i).val ≠ (old i).val →
      P.WitnessedAt newBoundary newLive new i) :
    P.Witnessed newBoundary newLive new := by
  intro i hi
  by_cases heq : (new i).val = (old i).val
  · rcases hwitness i (hlive hi) with hb | hfull | ⟨j,hj,hji,hfirst⟩
    · exact Or.inl (heq ▸ hboundary hb)
    · exact Or.inr (Or.inl (heq.trans hfull))
    · by_cases hjnew : j ∈ newLive
      · refine Or.inr (Or.inr ⟨j,hjnew,hji,?_⟩)
        have hkeep : (old i).val ∈ P.support new j := hretains j hjnew _ hfirst
        have hinew : (old i).val ∈ P.support new i := by
          rw [←heq]
          exact P.endpoint_mem new i
        rw [heq]
        exact P.first_survives_with_witness hlive hshort hfirst hkeep hi
          (Ne.symm hji) hinew
      · exact Or.inl (heq ▸ hfinished i hi j hj hjnew hji hfirst)
  · exact hchanged i hi heq

theorem full_witnessed (boundary : Finset A) (live : Finset I) :
    P.Witnessed boundary live P.full := by
  intro i _
  exact Or.inr (Or.inl rfl)

/-- Truncate one live prefix at the first shared vertex of another live
prefix. This is the elementary interior-marker reduction. -/
theorem cutOne_witnessed (boundary : Finset A) (live : Finset I)
    (endpoints : P.PrefixEnd) (hwitness : P.Witnessed boundary live endpoints)
    {i j : I} {a : A} (hi : i ∈ live) (hj : j ∈ live) (hji : j ≠ i)
    (ha : a ∈ P.support endpoints i) (hfirst : P.IsFirst live endpoints j a) :
    P.Witnessed boundary live (P.cutOne endpoints i a ha) := by
  have hshared : P.Shared live endpoints i a := ⟨ha,j,hj,hji,hfirst.1.1⟩
  apply P.witnessed_shortens hwitness (Finset.Subset.refl _) (Finset.Subset.refl _)
    (P.cutOne_shortens endpoints i a ha)
  · intro l _ b hb
    exact P.first_mem_cutOne live endpoints i a hshared hb
  · intro l hl m hm hmnot
    exact False.elim (hmnot hm)
  · intro l hl hchanged
    have hli : l=i := by
      by_contra hli
      exact hchanged (congrArg Subtype.val (P.cutOne_ne endpoints i a ha hli))
    subst l
    refine Or.inr (Or.inr ⟨j,hj,hji,?_⟩)
    rw [P.cutOne_same endpoints i a ha]
    have hkeep : a ∈ P.support (P.cutOne endpoints i a ha) j := by
      have heq := P.cutOne_ne endpoints i a ha hji
      simpa only [support,heq] using hfirst.1.1
    exact P.first_survives_with_witness (Finset.Subset.refl _)
      (P.cutOne_shortens endpoints i a ha) hfirst hkeep hi (Ne.symm hji)
      (by simpa only [P.cutOne_same endpoints i a ha] using
        P.endpoint_mem (P.cutOne endpoints i a ha) i)

section Measure

variable [Fintype I]

def lengthSum (endpoints : P.PrefixEnd) : ℕ := ∑ i, P.rank i (endpoints i).val

theorem lengthSum_mono {old new : P.PrefixEnd} (h : P.Shortens old new) :
    P.lengthSum new ≤ P.lengthSum old := Finset.sum_le_sum (fun i _ => h i)

theorem lengthSum_lt {old new : P.PrefixEnd} (h : P.Shortens old new)
    (hstrict : ∃ i, P.rank i (new i).val < P.rank i (old i).val) :
    P.lengthSum new < P.lengthSum old := by
  obtain ⟨i,hi⟩ := hstrict
  exact Finset.sum_lt_sum (fun j _ => h j) ⟨i,Finset.mem_univ _,hi⟩

theorem cutOne_lengthSum_lt (endpoints : P.PrefixEnd) (i : I) (a : A)
    (ha : a ∈ P.support endpoints i) (hne : a ≠ (endpoints i).val) :
    P.lengthSum (P.cutOne endpoints i a ha) < P.lengthSum endpoints := by
  apply P.lengthSum_lt (P.cutOne_shortens endpoints i a ha)
  refine ⟨i,?_⟩
  rw [P.cutOne_same endpoints i a ha]
  have hle := ((P.mem_support endpoints i a).mp ha).2
  have hrank : P.rank i a ≠ P.rank i (endpoints i).val := by
    intro heq
    exact hne (P.rank_injective i (P.support_subset endpoints i ha)
      (endpoints i).property heq)
  omega

end Measure
end Congest.PrefixSystem.System
