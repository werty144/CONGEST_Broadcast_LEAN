import Congest.NodePhaseRoutes
import Congest.NodePhaseRemoval
import Congest.InstallationTransport

/-! The actual tagged finalization loop installs the verified payload records. -/

namespace Congest.NodePhaseInstallation

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset LocalTokenRefinement NodePhaseRoutes

noncomputable section
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)
local instance graphDecidable : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _
variable [LinearOrder (Delivery.Token cfg color)]
variable (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
local instance acceptedDecidable : Decidable (cfg.accepted color trace) := Classical.propDecidable _

theorem keep_initial (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hresident : ∀ v, (node v).ack.resident = NodePhaseRemoval.ackResidents cfg color trace v)
    (hcolors : ∀ v, (node v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (node v).accepted = decide (cfg.accepted color trace)) (v : V) :
    (NodePhase.initializeKeep (view cfg.graph v) (node v)).keep.transport.resident =
      univ.filter (fun i => TokenExtension.extendStart (successId cfg color trace)
        (keepStart cfg color trace hpositive) i = some v) := by
  rw [NodePhaseRemoval.initializeKeep_residents cfg color trace node hresident hcolors haccepted]
  ext j
  constructor
  · rintro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hkept,hv⟩ := mem_filter.mp hi
    simp only [mem_filter,mem_univ,true_and]
    change TokenExtension.extendStart (successId cfg color trace) _ (successId cfg color trace i) = _
    rw [TokenExtension.start_embed _ (successId_injective cfg color trace)]
    simp [keepStart,RouteExecution.start,hkept,keepPosition,hv]
  · intro hj
    have hl := (mem_filter.mp hj).2
    have himage : ∃ i, successId cfg color trace i = j := by
      by_contra hn
      rw [TokenExtension.start_outside _ _ _ hn] at hl
      cases hl
    obtain ⟨i,rfl⟩ := himage
    rw [TokenExtension.start_embed _ (successId_injective cfg color trace)] at hl
    by_cases hi : i ∈ kept cfg color trace
    · have hv : cfg.embed i.val.1.val = v := by
        simpa [keepStart,RouteExecution.start,hi,keepPosition] using hl
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩,rfl⟩
    · simp [keepStart,RouteExecution.start,hi] at hl

def fullTag : NodePhase.Token V cfg.r → NodePhase.Tag cfg.r :=
  Function.extend (successId cfg color trace)
    (fun i => ⟨PhaseMetadata.canonicalTag cfg color trace i⟩) (fun _ => ⟨(0,0)⟩)

@[simp] theorem fullTag_success (i : Successful cfg color trace) :
    fullTag cfg color trace (successId cfg color trace i) =
      ⟨PhaseMetadata.canonicalTag cfg color trace i⟩ :=
  (successId_injective cfg color trace).extend_apply _ _ i

theorem finalization_metadata (tagBits : ℕ)
    (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
    (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hresident : ∀ v, (node v).ack.resident = NodePhaseRemoval.ackResidents cfg color trace v)
    (hcolors : ∀ v, (node v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (node v).accepted = decide (cfg.accepted color trace))
    (choices : (NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).Choices) :
    ∀ v i, i ∈ ((NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).eval
      cfg.graph node choices v).keep.transport.seen →
      ((NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).eval
        cfg.graph node choices v).keep.value i = fullTag cfg color trace i := by
  let initial : Global cfg.graph
      (LocalTaggedPointerProgram.Frame V (NodePhase.Token V cfg.r) (NodePhase.Tag cfg.r)) :=
    fun v => ⟨(node v).ack.previous,(NodePhase.initializeKeep (view cfg.graph v) (node v)).keep⟩
  have hi : ∀ v i, i ∈ (initial v).tagged.transport.resident ∨
      i ∈ (initial v).tagged.transport.seen → (initial v).tagged.value i = fullTag cfg color trace i := by
    intro v j hj
    have hr : j ∈ (NodePhase.initializeKeep (view cfg.graph v) (node v)).keep.transport.resident := by
      rcases hj with hj | hj
      · exact hj
      · exact hj
    have him := hr
    rw [NodePhaseRemoval.initializeKeep_residents cfg color trace node hresident hcolors haccepted] at him
    obtain ⟨i,hi,rfl⟩ := mem_image.mp him
    change (NodePhase.initializeKeep (view cfg.graph v) (node v)).keep.value
      (successId cfg color trace i) = fullTag cfg color trace (successId cfg color trace i)
    rw [fullTag_success]
    exact NodePhaseRemoval.initializeKeep_resident_tag cfg color trace node
      hresident hcolors haccepted v i hr
  let ptrChoices := unframeChoices (NodePhase.State V cfg.r)
    (LocalTaggedPointerProgram.run cfg.cap tagBits (8*cfg.H) tagEncode) choices.2.2.1
  have hm := LocalTaggedPointerProgram.run_metadata cfg.graph cfg.cap tagBits (8*cfg.H)
    tagEncode initial ptrChoices (fullTag cfg color trace) hi
  intro v i hseen
  have hs : i ∈ ((LocalTaggedPointerProgram.run cfg.cap tagBits (8*cfg.H) tagEncode).eval
      cfg.graph initial ptrChoices v).tagged.transport.seen := by
    simpa only [NodePhase.finalization,eval_seq,eval_local,eval_focus,
      NodePhase.initializeKeep,initial,ptrChoices] using hseen
  simpa only [NodePhase.finalization,eval_seq,eval_local,eval_focus,
    NodePhase.initializeKeep,initial,ptrChoices] using hm v i (Or.inr hs)

theorem keep_seen_image (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hcore : Core (fullKeepState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => (node v).keep.transport)) (v : V) :
    (node v).keep.transport.seen =
      ((finalizationExecution cfg color trace hpositive (8*cfg.H)).seen v).image
        (successId cfg color trace) := by
  rw [hcore.seen v]
  have hh := TokenExtension.capped_seen_image (successId cfg color trace)
    (successId_injective cfg color trace) cfg.cap (keepTape cfg color trace hpositive)
    (keepStart cfg color trace hpositive) (8*cfg.H) (keep_good cfg color trace hpositive)
    (8*cfg.H) le_rfl v
  ext j
  have hj := congrArg (fun s : Finset (NodePhase.Token V cfg.r) => j ∈ s) hh
  simpa only [fullKeepState,finalizationExecution,keepTape,keepStart,keepLength,keepPosition,
    mem_image] using (Iff.of_eq hj)

theorem keep_users_image (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hcore : Core (fullKeepState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => (node v).keep.transport)) (v w : V) :
    (node v).keep.transport.users w =
      ((finalizationExecution cfg color trace hpositive (8*cfg.H)).users s(v,w)).image
        (successId cfg color trace) := by
  rw [hcore.users v w]
  have hh := TokenExtension.capped_users_image (successId cfg color trace)
    (successId_injective cfg color trace) cfg.cap (keepTape cfg color trace hpositive)
    (keepStart cfg color trace hpositive) (8*cfg.H) (keep_good cfg color trace hpositive)
    (8*cfg.H) le_rfl s(v,w)
  ext j
  have hj := congrArg (fun s : Finset (NodePhase.Token V cfg.r) => j ∈ s) hh
  simpa only [fullKeepState,finalizationExecution,keepTape,keepStart,keepLength,keepPosition,
    mem_image] using (Iff.of_eq hj)


variable [LocalSlots.Labeling V]

/-- The identifier recipe reads the supplied node identifier and local trial. -/
def wireCode (i : NodePhase.Token V cfg.r) : ℕ :=
  cfg.r * LocalSlots.Labeling.id (NodePhase.origin i) + (NodePhase.trial i).val

@[simp] theorem wireCode_success (i : Successful cfg color trace) :
    wireCode cfg (successId cfg color trace i) = PhaseInstallation.tagCode cfg color trace i := rfl

/-- All fields of the locally constructed record table have their canonical
path meaning. This is a theorem about the real memory, not an input table. -/
theorem installed_records
    (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hcore : Core (fullKeepState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => (node v).keep.transport))
    (hprevious : ∀ v (i : Successful cfg color trace),
      i ∈ (finalizationExecution cfg color trace hpositive (8*cfg.H)).seen v →
      (node v).sample.walk.previous (successId cfg color trace i) =
        (execution cfg color trace (8*cfg.H)).previous v i.val)
    (hstamp : ∀ v (i : Successful cfg color trace),
      (node v).ack.stamp (successId cfg color trace i) =
        (ackExecution cfg color trace hpositive (8*cfg.H)).firstTime v i)
    (htag : ∀ v (i : Successful cfg color trace),
      i ∈ (finalizationExecution cfg color trace hpositive (8*cfg.H)).seen v →
      (node v).keep.value (successId cfg color trace i) =
        ⟨PhaseMetadata.canonicalTag cfg color trace i⟩)
    (k bits : ℕ) (known : V → Fin k → Option (NodePayload.Value bits)) :
    NodePayloadDelivery.InstalledRecords cfg color trace hpositive k bits
      (fun v => PhaseInstallation.payloadState (wireCode cfg) k bits cfg.cap
        (view cfg.graph v) (NodePhase.installation (wireCode cfg) (node v)) (known v)) := by
  let tags := fun (_ : V) (i : Successful cfg color trace) => PhaseMetadata.canonicalTag cfg color trace i
  let small := fun v => PhaseInstallation.projection cfg color trace hpositive tags v
  let big := fun v => NodePhase.installation (wireCode cfg) (node v)
  have hcanon := PhaseInstallation.installed_records cfg color trace hpositive tags
    (fun _ _ _ => rfl) k bits known
  intro v port record
  have hkept : (big v).kept = (small v).kept.image (successId cfg color trace) :=
    keep_seen_image cfg color trace hpositive node hcore v
  have htoward : ∀ i ∈ (small v).kept,
      (big v).toward (successId cfg color trace i) = (small v).toward i := hprevious v
  have hhop : ∀ i ∈ (small v).kept,
      (big v).hop (successId cfg color trace i) = (small v).hop i := by
    intro i _
    exact congrArg (fun t : Option ℕ => t.getD 0) (hstamp v i)
  have htag' : ∀ i ∈ (small v).kept,
      (big v).tag (successId cfg color trace i) = (small v).tag i := by
    intro i hi
    exact congrArg ULift.down (htag v i hi)
  have hids : ∀ w, (big v).edgeIds w = (small v).edgeIds w := by
    intro w
    change ((node v).keep.transport.users w).image (wireCode cfg) = _
    rw [keep_users_image cfg color trace hpositive node hcore v w]
    rw [image_image]
    rfl
  exact (InstallationTransport.records_membership (successId cfg color trace)
    (PhaseInstallation.tagCode cfg color trace) (wireCode cfg) (small v) (big v)
    hkept (wireCode_success cfg color trace) htoward hhop htag' hids port.val record).trans
      (hcanon v port record)

end
end Congest.NodePhaseInstallation
