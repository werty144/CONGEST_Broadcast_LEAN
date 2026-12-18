import Congest.NodePhaseInstallation

/-! Exact post-sampling semantics of the actual ACK, keep, and installation code. -/

namespace Congest.NodePhasePost

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset LocalTokenRefinement NodePhaseRoutes NodePhaseInstallation

noncomputable section
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)
local instance graphDecidable : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _
variable [LinearOrder (Delivery.Token cfg color)]
variable (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
local instance acceptedDecidable : Decidable (cfg.accepted color trace) := Classical.propDecidable _

variable (bits tagBits : ℕ)
variable (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
variable (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))

def program : Program V (NodePhase.State V cfg.r) (NodePhase.State V cfg.r) :=
  (NodePhase.acknowledgements cfg.r cfg.cap bits (8*cfg.H) encode).seq
    (NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode)

set_option maxHeartbeats 800000 in
/-- The local phase tail publishes precisely the analyzed next remaining
set and installs exactly the path records consumed by the payload program. -/
theorem contract (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hinitial : ∀ v,
      (if (node v).accepted && (node v).colors.blue then (node v).sample.walk.resident else ∅) =
        univ.filter (fun i => TokenExtension.extendStart (successId cfg color trace)
          (ackStart cfg color trace hpositive) i = some v))
    (hprevious : cfg.accepted color trace → ∀ v (i : Successful cfg color trace),
      (node v).sample.walk.previous (successId cfg color trace i) =
        (execution cfg color trace (8*cfg.H)).previous v i.val)
    (hcolors : ∀ v, (node v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (node v).accepted = decide (cfg.accepted color trace))
    (choices : (program cfg bits tagBits encode tagEncode).Choices) :
    let out := (program cfg bits tagBits encode tagEncode).eval cfg.graph node choices
    (∀ v, NodePhase.nextStatus (out v) =
      (⟨decide (v ∈ cfg.remainingVertices color trace),decide (v = cfg.source)⟩ : NodePhase.Status V)) ∧
    (∀ (k payloadBits : ℕ) (known : V → Fin k → Option (NodePayload.Value payloadBits)),
      NodePayloadDelivery.InstalledRecords cfg color trace hpositive k payloadBits
        (fun v => PhaseInstallation.payloadState (wireCode cfg) k payloadBits cfg.cap
          (view cfg.graph v) (NodePhase.installation (wireCode cfg) (out v)) (known v))) := by
  let ackNode := (NodePhase.acknowledgements cfg.r cfg.cap bits (8*cfg.H) encode).eval
    cfg.graph node choices.1
  let out := (NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).eval
    cfg.graph ackNode choices.2
  have hcack := acknowledgement_core cfg color trace hpositive bits encode node
    hinitial hprevious choices.1
  change Core (fullAckState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
    (fun v => (ackNode v).ack) at hcack
  have hres : ∀ v, (ackNode v).ack.resident = NodePhaseRemoval.ackResidents cfg color trace v := by
    intro v
    exact ack_resident_image cfg color trace hpositive ackNode hcack v
  have hcol : ∀ v, (ackNode v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v := by
    intro v
    exact (NodePhase.ack_colors cfg.graph cfg.r cfg.cap bits (8*cfg.H) encode node choices.1 v).trans (hcolors v)
  have hacc : ∀ v, (ackNode v).accepted = decide (cfg.accepted color trace) := by
    intro v
    simpa only [ackNode,NodePhase.acknowledgements,eval_seq,eval_local,eval_focus,NodePhase.initializeAck]
      using haccepted v
  have hinitKeep := keep_initial cfg color trace hpositive ackNode hres hcol hacc
  have hptrKeep := ack_previous cfg color trace hpositive ackNode hcack
  have hckeep := finalization_core cfg color trace hpositive bits tagBits encode tagEncode
    ackNode hinitKeep hptrKeep choices.2
  change Core (fullKeepState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
    (fun v => (out v).keep.transport) at hckeep
  have hmeta := finalization_metadata cfg color trace tagBits tagEncode ackNode hres hcol hacc choices.2
  constructor
  · intro v
    have h := NodePhaseRemoval.nextStatus_eq cfg color trace ackNode hres hcol hacc v
    simpa only [program,eval_seq,NodePhase.finalization,eval_local,eval_focus,NodePhase.nextStatus,
      NodePhase.initializeKeep,ackNode] using h
  · intro k payloadBits known
    apply NodePhaseInstallation.installed_records cfg color trace hpositive out hckeep
    · intro v i hi
      have hkept := ((finalization_records cfg color trace hpositive i v).mp hi).1
      have ha := ((Delivery.removed_iff cfg color trace i.val.1).mp (mem_filter.mp hkept).2).1
      simpa only [out,ackNode,NodePhase.finalization,NodePhase.acknowledgements,eval_seq,eval_local,
        eval_focus,NodePhase.initializeKeep,NodePhase.initializeAck] using hprevious ha v i
    · intro v i
      have h := ack_stamp cfg color trace hpositive ackNode hcack v i
      simpa only [out,NodePhase.finalization,eval_seq,eval_local,eval_focus,NodePhase.initializeKeep] using h
    · intro v i hi
      have hseen : successId cfg color trace i ∈ (out v).keep.transport.seen := by
        rw [keep_seen_image cfg color trace hpositive out hckeep v]
        exact mem_image.mpr ⟨i,hi,rfl⟩
      have h := hmeta v (successId cfg color trace i) hseen
      simpa only [fullTag_success] using h

end
end Congest.NodePhasePost
