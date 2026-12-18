import Congest.PrefixSecond
import Congest.PrefixCycleFinish

/-! A closed receiver cycle with two shared points per prefix can finish. -/

namespace Congest.PrefixSystem.System.State.Regular

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable {P : Congest.PrefixSystem.System I A} {state : P.State}

theorem finish_two_point_cycle (R : state.Regular P)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    (hB : state.NoBoundaryMarker P) (S : Finset I)
    (hne : S.Nonempty) (hsub : S ⊆ state.live)
    (hnext : ∀ i ∈ S, R.next i ∈ S)
    (htwo : ∀ i ∈ S, ∀ a, P.Shared state.live state.ends i a →
      a = R.mark i ∨ a = (state.ends i).val) :
    ∃ other : P.State, other.measure P < state.measure P := by
  classical
  have hinj : Set.InjOn R.next (S : Set I) :=
    fun i hi j hj heq => R.next_bij.2.1 (hsub hi) (hsub hj) heq
  have hbij : Set.BijOn R.next (S : Set I) (S : Set I) :=
    ⟨hnext,hinj,Finset.surjOn_of_injOn_of_card_le R.next hnext hinj le_rfl⟩
  let c : Component I A := .cycles S R.next R.mark
  have hvalid : c.Valid P state.ends := by
    refine ⟨hne,hbij,?_,?_,?_⟩
    · intro i hi
      exact R.next_ne i (hsub hi)
    · intro i hi
      exact ⟨(R.first i (hsub hi)).1.1,R.next_end i (hsub hi),R.internal i (hsub hi)⟩
    · intro i hi j hj hij a hai haj
      rcases htwo i hi a ⟨hai,j,hsub hj,Ne.symm hij,haj⟩ with hmark | hend
      · have howner := R.marker_owners hmin (hsub hi) (hsub hj) (hmark ▸ haj)
        exact Or.inl ⟨howner.resolve_left (Ne.symm hij),hmark⟩
      · rcases htwo j hj a ⟨haj,i,hsub hi,hij,hai⟩ with hmark | hendj
        · have howner := R.marker_owners hmin (hsub hj) (hsub hi) (hmark ▸ hai)
          exact Or.inr ⟨howner.resolve_left hij,hmark⟩
        · exact False.elim (hij (R.end_inj (hsub hi) (hsub hj) (hend.symm.trans hendj)))
  have hold : Disjoint (c.support P state.ends)
      (P.finishedSupport state.ends state.components) := by
    apply Finset.disjoint_left.mpr
    intro a hac hfinished
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp hac
    exact R.avoids_all_finished hB (hsub hi) hai hfinished
  have houtside : ∀ j ∈ state.live, j ∉ c.indices →
      Disjoint (P.support state.ends j) (c.support P state.ends) := by
    intro j hj hjnot
    apply Finset.disjoint_left.mpr
    intro a haj hac
    obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp hac
    have hji : j ≠ i := by
      intro heq
      exact hjnot (heq ▸ hi)
    rcases htwo i hi a ⟨hai,j,hj,hji,haj⟩ with hmark | hend
    · rcases R.marker_owners hmin (hsub hi) hj (hmark ▸ haj) with heq | heq
      · exact hji heq
      · exact hjnot (heq ▸ hnext i hi)
    · obtain ⟨l,hl,hli⟩ := hbij.2.2 hi
      have hmark : a=R.mark l := by
        rw [hend,←hli,R.next_end l (hsub hl)]
      rcases R.marker_owners hmin (hsub hl) hj (hmark ▸ haj) with heq | heq
      · exact hjnot (heq ▸ hl)
      · exact hjnot (heq ▸ hnext l hl)
  exact state.isolated_component_step P c hvalid hsub rfl hold houtside

end Congest.PrefixSystem.System.State.Regular
