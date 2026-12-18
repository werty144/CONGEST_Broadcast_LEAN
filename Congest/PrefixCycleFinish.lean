import Congest.PrefixFinish

/-! Finishing an isolated component with no exposed boundary. -/

namespace Congest.PrefixSystem.System

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable (P : Congest.PrefixSystem.System I A)

namespace State

theorem isolated_component_step (state : P.State) (c : Component I A)
    (hvalid : c.Valid P state.ends)
    (hsub : c.indices ⊆ state.live)
    (hboundary : c.boundary P state.ends = ∅)
    (hold : Disjoint (c.support P state.ends)
      (P.finishedSupport state.ends state.components))
    (houtside : ∀ j ∈ state.live, j ∉ c.indices →
      Disjoint (P.support state.ends j) (c.support P state.ends)) :
    ∃ other : P.State, other.measure P < state.measure P := by
  classical
  have hshort : P.Shortens state.ends state.ends := Shortens.refl P state.ends
  have hkeep : ∀ i ∉ state.live, state.ends i = state.ends i := fun _ _ => rfl
  have hbound : P.boundaries state.ends (insert c state.components) =
      P.boundaries state.ends state.components := by
    unfold boundaries
    rw [Finset.biUnion_insert,hboundary,Finset.empty_union]
  have hprotected : P.finishedSupport state.ends (insert c state.components) =
      c.support P state.ends ∪ P.finishedSupport state.ends state.components := by
    exact Finset.biUnion_insert
  have hsep : ∀ d ∈ state.components,
      Disjoint (c.support P state.ends) (d.support P state.ends) := by
    intro d hd
    apply hold.mono_right
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨d,hd,ha⟩
  have hwitness : P.Witnessed (P.boundaries state.ends (insert c state.components))
      (state.live \ c.indices) state.ends := by
    rw [hbound]
    apply P.witnessed_shortens state.witnessed (Finset.Subset.refl _)
      Finset.sdiff_subset hshort
    · intro j hj a ha
      exact ha.1.1
    · intro i hi j hj hjnot hji hfirst
      have hjc : j ∈ c.indices := by
        by_contra hn
        exact hjnot (Finset.mem_sdiff.mpr ⟨hj,hn⟩)
      have hsep' := houtside i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
      exact False.elim (Finset.disjoint_left.mp hsep' (P.endpoint_mem state.ends i)
        (Finset.mem_biUnion.mpr ⟨j,hjc,hfirst.1.1⟩))
    · intro i hi hchanged
      exact False.elim (hchanged rfl)
  have havoid : P.AvoidsFinished
      (P.finishedSupport state.ends (insert c state.components))
      (P.boundaries state.ends (insert c state.components))
      (state.live \ c.indices) state.ends := by
    rw [hbound,hprotected]
    intro i hi a hai hfinished
    obtain ⟨hiold,hinot⟩ := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp hfinished with hc | hold
    · exact False.elim (Finset.disjoint_left.mp (houtside i hiold hinot) hai hc)
    · exact state.avoids i hiold a hai hold
  let other := state.finishFresh P state.ends hshort hkeep c hvalid hsub hsep hwitness havoid
  exact ⟨other,state.finishFresh_measure_lt P state.ends hshort hkeep c hvalid hsub
    hsep hwitness havoid⟩

end State
end Congest.PrefixSystem.System
