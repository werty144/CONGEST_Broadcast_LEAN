import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! A minimal nonempty finite forward-invariant set is a single cycle. -/

namespace Congest.PrefixSystem

universe u
variable {I : Type u} [DecidableEq I]

theorem exists_minimal_cycle (L : Finset I) (f : I → I)
    (hne : L.Nonempty) (hmap : ∀ x ∈ L, f x ∈ L) :
    ∃ S : Finset I, S.Nonempty ∧ S ⊆ L ∧
      Set.BijOn f (S : Set I) (S : Set I) ∧
      ∀ T : Finset I, T.Nonempty → T ⊆ S →
        (∀ x ∈ T, f x ∈ T) → T=S := by
  classical
  let candidates : Finset (Finset I) := L.powerset.filter fun S =>
    S.Nonempty ∧ ∀ x ∈ S, f x ∈ S
  have hL : L ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hne,hmap⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_min_image candidates Finset.card ⟨L,hL⟩
  obtain ⟨hSsub,hSne,hSmap⟩ := Finset.mem_filter.mp hS
  have hsubset : S ⊆ L := Finset.mem_powerset.mp hSsub
  have hminimal : ∀ T : Finset I, T.Nonempty → T ⊆ S →
      (∀ x ∈ T, f x ∈ T) → T=S := by
    intro T hTne hTsub hTmap
    have hT : T ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hTsub.trans hsubset),hTne,hTmap⟩
    exact Finset.eq_of_subset_of_card_le hTsub (hmin T hT)
  have himagesub : S.image f ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hSmap y hy
  have himagemap : ∀ x ∈ S.image f, f x ∈ S.image f := by
    intro x hx
    exact Finset.mem_image.mpr ⟨x,himagesub hx,rfl⟩
  have himage : S.image f = S :=
    hminimal _ (hSne.image f) himagesub himagemap
  have hinjective : Set.InjOn f (S : Set I) := by
    apply Finset.card_image_iff.mp
    rw [himage]
  have hsurjective : Set.SurjOn f (S : Set I) (S : Set I) := by
    intro x hx
    have hximage : x ∈ S.image f := himage.symm ▸ hx
    obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hximage
    exact ⟨y,hy,heq⟩
  exact ⟨S,hSne,hsubset,⟨hSmap,hinjective,hsurjective⟩,hminimal⟩

end Congest.PrefixSystem
