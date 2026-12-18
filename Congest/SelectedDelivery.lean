import Congest.Runtime
import Congest.DeliveryNetwork

/-!
The hierarchy used by the stopping rule is the very same recorded hierarchy
whose physical reverse-phase schedule is proved to broadcast. This links
successful stopping and packet correctness without a per-attempt correctness
assumption. The final BFS branch is handled by the standard fallback.
-/

namespace Congest.SelectedDelivery

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] [LocalSlots.Labeling V]
variable (C : Runtime.Context V) (a : ℕ) (ω : C.Outcome a)

theorem stop_success (hstop : C.stop a ω < C.last) :
    C.success a ω ⟨C.stop a ω,hstop⟩ = true := by
  have h := FiniteDoubling.stop_success (C.success a ω)
  change FiniteDoubling.stop (C.success a ω) < C.last at hstop
  simpa only [Runtime.Context.stop,FiniteDoubling.successAt,dif_pos hstop] using h

theorem stop_singleton (hstop : C.stop a ω < C.last) :
    (RecordedHierarchy.current (C.hierarchy (C.stop a ω))
      (ω ⟨C.stop a ω,hstop⟩ (Fin.last (C.phaseCount a)))).val = {C.source} := by
  have h := stop_success C a ω hstop
  exact of_decide_eq_true h

def schedule (hω : 0 < (C.law a).weight ω) (hstop : C.stop a ω < C.last) :
    ℕ → Set (V × V × Fin C.data.k) :=
  DeliveryNetwork.schedule (C.hierarchy (C.stop a ω)) (C.phaseCount a)
    (ω ⟨C.stop a ω,hstop⟩) (C.positive_attempt a ω hω ⟨C.stop a ω,hstop⟩)
    C.data.k (C.guess (C.stop a ω))

def deadline : ℕ :=
  DeliveryNetwork.phaseDuration (C.hierarchy (C.stop a ω)) (C.guess (C.stop a ω))*C.phaseCount a

theorem broadcast (hω : 0 < (C.law a).weight ω) (hstop : C.stop a ω < C.last) :
    Hierarchy.AllKnown Set.univ Set.univ
      (Communication.knowledge {vp : V × Fin C.data.k | vp.1 = C.source}
        (schedule C a ω hω hstop) (deadline C a ω)) := by
  apply DeliveryNetwork.broadcast_from_singleton
    (C.hierarchy (C.stop a ω)) (C.phaseCount a) (ω ⟨C.stop a ω,hstop⟩)
    (C.positive_attempt a ω hω ⟨C.stop a ω,hstop⟩)
    C.data.k (C.guess (C.stop a ω))
  · exact C.data.packets_le_trials_mul_guess (C.initial_le_guess _)
  · exact stop_singleton C a ω hstop

theorem physical (hω : 0 < (C.law a).weight ω) (hstop : C.stop a ω < C.last)
    (t : ℕ) (u v : V) (packet : Fin C.data.k)
    (h : (u,v,packet) ∈ schedule C a ω hω hstop t) : C.graph.Adj u v :=
  DeliveryNetwork.graph_local _ _ _ _ _ _ t u v packet h

theorem capacity (hω : 0 < (C.law a).weight ω) (hstop : C.stop a ω < C.last)
    (t : ℕ) (m m' : V × V × Fin C.data.k)
    (hm : m ∈ schedule C a ω hω hstop t) (hm' : m' ∈ schedule C a ω hω hstop t)
    (he : s(m.1,m.2.1) = s(m'.1,m'.2.1)) : m = m' :=
  DeliveryNetwork.edge_capacity _ _ _ _ _ _ t m m' hm hm' he

theorem deadline_bound (bfs : ℕ) :
    deadline C a ω ≤ C.budget a bfs*C.guess (C.stop a ω) := by
  have h := C.data.attempt_budget a (C.initial_le_guess (C.stop a ω))
  have hd : deadline C a ω ≤ Parameters.attemptRounds a C.data.n C.data.R
      (C.data.horizon (C.guess (C.stop a ω))) (C.guess (C.stop a ω)) := by
    unfold deadline DeliveryNetwork.phaseDuration Runtime.Context.hierarchy
      RunParameters.Data.setup Runtime.Context.phaseCount Parameters.attemptRounds
      Parameters.deliveryRounds
    nlinarith
  apply (hd.trans h).trans
  unfold Runtime.Context.budget
  nlinarith

end
end Congest.SelectedDelivery
