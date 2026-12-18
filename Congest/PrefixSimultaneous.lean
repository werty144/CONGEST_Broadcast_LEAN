import Congest.PrefixStructure

/-! Simultaneous second-intersection cuts preserve all endpoint witnesses. -/

namespace Congest.PrefixSystem.System.State.Regular

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable {P : Congest.PrefixSystem.System I A} {state : P.State}

theorem simultaneous_second_step (R : state.Regular P)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (new : P.PrefixEnd) (hshort : P.Shortens state.ends new)
    (hkeep : ∀ i ∉ state.live, new i = state.ends i)
    (hstrict : ∃ i, P.rank i (new i).val < P.rank i (state.ends i).val)
    (hretains : ∀ i ∈ state.live, ∀ a, P.IsFirst state.live state.ends i a →
      a ∈ P.support new i)
    (hchanged : ∀ j ∈ state.live, (new j).val ≠ (state.ends j).val →
      ∃ i ∈ state.live, i ≠ j ∧
        P.IsSecond state.live state.ends i (R.mark i) (new j).val ∧
        R.mark i ∉ P.support new (R.next i) ∧
        (new j).val ∈ P.support new i) :
    ∃ other : P.State, other.measure P < state.measure P := by
  have hwitness : P.Witnessed (P.boundaries state.ends state.components)
      state.live new := by
    apply P.witnessed_shortens state.witnessed (Finset.Subset.refl _)
      (Finset.Subset.refl _) hshort hretains
    · intro i hi j hj hjnot
      exact False.elim (hjnot hj)
    · intro j hj hchange
      obtain ⟨i,hi,hij,hsecond,hgone,hnewi⟩ := hchanged j hj hchange
      have hnotShared : ¬P.Shared state.live new i (R.mark i) := by
        rintro ⟨_,l,hl,hli,hlmem⟩
        rcases R.marker_owners hmin hi hl (P.support_mono hshort l hlmem) with heq | heq
        · exact hli heq
        · exact hgone (heq ▸ hlmem)
      refine Or.inr (Or.inr ⟨i,hi,hij,?_⟩)
      apply P.second_becomes_first (Finset.Subset.refl _) hshort hsecond hnotShared
      exact ⟨hnewi,j,hj,Ne.symm hij,P.endpoint_mem new j⟩
  let other := state.reconfigure P new hshort hkeep hwitness
  refine ⟨other,?_⟩
  exact Nat.add_lt_add_left (P.lengthSum_lt hshort hstrict) state.live.card

end Congest.PrefixSystem.System.State.Regular
