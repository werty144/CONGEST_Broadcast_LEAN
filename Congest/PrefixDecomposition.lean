import Congest.PrefixBoundary
import Congest.PrefixCycleReduction

/-!
# Finite prefix decomposition, from foundations

Every finite system of simple ordered paths with private starting points
admits a decomposition into full paths, stars, and two-intersection cycle
components. The proof minimizes the number of live paths plus the sum of
their endpoint ranks, and checks every shortening or finishing move.
-/

namespace Congest.PrefixSystem.System

universe u v

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]

theorem exists_decomposition (P : Congest.PrefixSystem.System I A) :
    ∃ state : P.State, state.live = ∅ := by
  classical
  obtain ⟨state,hmin⟩ := State.exists_minimum P
  refine ⟨state,?_⟩
  by_contra hne
  have hB : state.NoBoundaryMarker P := by
    intro i hi hmarker hboundary
    obtain ⟨other,hlt⟩ := state.boundary_marker_step P i hi hmarker hboundary
    exact (not_lt_of_ge (hmin other)) hlt
  let R := state.regular P hmin hB
  let D := R.secondData hmin
  let C := State.Regular.receiverCycle D (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨other,hlt⟩ := C.cycle_step hmin hB
  exact (not_lt_of_ge (hmin other)) hlt

theorem exists_finished (P : Congest.PrefixSystem.System I A) :
    ∃ state : P.State, state.live = ∅ := P.exists_decomposition

end Congest.PrefixSystem.System
