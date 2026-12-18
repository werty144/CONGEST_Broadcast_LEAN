import Congest.Delivery
import Congest.CommunicationSequence

/-!
# One physical packet execution for the complete sampled hierarchy

This file concatenates the actual phase schedules in reverse order. It
proves graph adjacency, one message per undirected edge per round, and full
payload knowledge at every vertex by the summed delivery deadline.
-/

namespace Congest.DeliveryNetwork

open Delivery Delivery.Recorded

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex] [LocalSlots.Labeling Vertex]
variable (setup : HierarchyKernel.Setup Vertex) (T : ℕ)
variable (history : RecordedHierarchy.History setup T)
variable (hpositive : 0 < (RecordedHierarchy.law setup T).weight history)

def phaseTransmissions (k : ℕ) (t : Fin T) : ℕ → Set (Vertex × Vertex × Fin k) :=
  Delivery.transmissions (setup.phaseConfig (phaseInput setup T history t))
    (phaseOutcome setup T history hpositive t).1 (phaseOutcome setup T history hpositive t).2
    (RecordedHierarchy.outcomeAt_positive setup T history hpositive t) k

def allTransmissions (k : ℕ) (t : ℕ) : ℕ → Set (Vertex × Vertex × Fin k) :=
  if ht : t < T then phaseTransmissions setup T history hpositive k ⟨t, ht⟩ else fun _ => ∅

def phaseDuration (guess : ℕ) : ℕ := setup.cap * (8 * setup.H + 16 * guess)

def schedule (k guess : ℕ) : ℕ → Set (Vertex × Vertex × Fin k) :=
  Communication.descendingSchedule (allTransmissions setup T history hpositive k)
    (phaseDuration setup guess) T

theorem phase_correct (k guess : ℕ) (hk : k ≤ setup.r * guess)
    (t : Fin T) (known : Set (Vertex × Fin k))
    (hknown : Hierarchy.AllKnown (W setup T history (t.val + 1)) Set.univ known) :
    Hierarchy.AllKnown (W setup T history t.val) Set.univ
      (Communication.knowledge known (phaseTransmissions setup T history hpositive k t)
        (phaseDuration setup guess)) := by
  let input := phaseInput setup T history t
  let output := phaseOutcome setup T history hpositive t
  have hnext : W setup T history (t.val + 1) =
      ↑((setup.phaseConfig input).remainingVertices output.1 output.2) :=
    W_succ setup T history hpositive t
  have hbase : W setup T history t.val = ↑(setup.phaseConfig input).baseVertices := by
    rw [setup.baseVertices_eq]
    exact W_castSucc setup T history t
  rw [hnext] at hknown
  rw [hbase]
  exact runPhase_correct (setup.phaseConfig input) output.1 output.2
    (RecordedHierarchy.outcomeAt_positive setup T history hpositive t) k guess hk known hknown

/-- Concrete network delivery, with all messages and causal knowledge
updates defined, from any positive sampled hierarchy that reaches source. -/
theorem broadcast_from_singleton (k guess : ℕ) (hk : k ≤ setup.r * guess)
    (hterminal : (RecordedHierarchy.current setup (history (Fin.last T))).val = {setup.source}) :
    Hierarchy.AllKnown Set.univ Set.univ
      (Communication.knowledge {vp : Vertex × Fin k | vp.1 = setup.source}
        (schedule setup T history hpositive k guess) (phaseDuration setup guess * T)) := by
  rw [schedule, Communication.knowledge_descending]
  have hterminalSet : W setup T history T = {setup.source} := by
    rw [W, TracePaths.at_last, hterminal]
    simp
  have hknown : Hierarchy.AllKnown (W setup T history T) Set.univ
      {vp : Vertex × Fin k | vp.1 = setup.source} := by
    intro v hv packet _hp
    simpa only [hterminalSet, Set.mem_singleton_iff] using hv
  have h := Communication.runDescending_correct (allTransmissions setup T history hpositive k)
    (phaseDuration setup guess) (W setup T history) Set.univ T
    (fun t ht known hk' => by
      rw [allTransmissions, dif_pos ht]
      exact phase_correct setup T history hpositive k guess hk ⟨t, ht⟩ known hk')
    {vp : Vertex × Fin k | vp.1 = setup.source} hknown
  rwa [W_initial setup T history hpositive] at h

theorem graph_local (k guess t : ℕ) (u v : Vertex) (packet : Fin k)
    (hm : (u, v, packet) ∈ schedule setup T history hpositive k guess t) : setup.graph.Adj u v := by
  have h := Communication.descending_preserves (allTransmissions setup T history hpositive k)
    (phaseDuration setup guess) T
    (fun messages => ∀ u v packet, (u, v, packet) ∈ messages → setup.graph.Adj u v)
    (by simp) (fun j hj localTime u v packet hmem => by
      rw [allTransmissions, dif_pos hj] at hmem
      exact Delivery.transmissions_adj
        (setup.phaseConfig (phaseInput setup T history ⟨j, hj⟩))
        (phaseOutcome setup T history hpositive ⟨j, hj⟩).1
        (phaseOutcome setup T history hpositive ⟨j, hj⟩).2
        (RecordedHierarchy.outcomeAt_positive setup T history hpositive ⟨j, hj⟩)
        k localTime u v packet hmem) t
  exact h u v packet hm

theorem edge_capacity (k guess t : ℕ) (m m' : Vertex × Vertex × Fin k)
    (hm : m ∈ schedule setup T history hpositive k guess t)
    (hm' : m' ∈ schedule setup T history hpositive k guess t)
    (he : s(m.1, m.2.1) = s(m'.1, m'.2.1)) : m = m' := by
  have h := Communication.descending_preserves (allTransmissions setup T history hpositive k)
    (phaseDuration setup guess) T
    (fun messages => ∀ m ∈ messages, ∀ m' ∈ messages,
      s(m.1, m.2.1) = s(m'.1, m'.2.1) → m = m')
    (by simp) (fun j hj localTime m hm m' hm' he => by
      rw [allTransmissions, dif_pos hj] at hm hm'
      exact Delivery.transmissions_capacity
        (setup.phaseConfig (phaseInput setup T history ⟨j, hj⟩))
        (phaseOutcome setup T history hpositive ⟨j, hj⟩).1
        (phaseOutcome setup T history hpositive ⟨j, hj⟩).2
        (RecordedHierarchy.outcomeAt_positive setup T history hpositive ⟨j, hj⟩)
        k localTime m m' hm hm' he) t
  exact h m hm m' hm' he

theorem deadline_le (guess : ℕ) (hH : setup.H ≤ 4 * guess) :
    phaseDuration setup guess * T ≤ 48 * setup.cap * guess * T :=
  Nat.mul_le_mul_right T (Pipeline.phase_deadline hH)

end
end Congest.DeliveryNetwork
