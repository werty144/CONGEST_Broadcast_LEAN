import Congest.PhaseMetadata

/-!
# Local route installation and the payload-record contract

The node-local recipe reads its finalization records, its original walk
predecessor, its ACK timestamp, and the bounded metadata received with the
keep message. Every field consumed by the payload program is then identified
with the canonical successful path. No global path is read by the recipe.
-/

namespace Congest.PhaseInstallation

open NetworkProgram Sampling Sampling.Flow.Exits PhaseKernel PhaseExecution PhaseMetadata Finset

universe u

structure Memory (Id Token : Type u) (r : ℕ) where
  kept : Finset Token
  toward : Token → Option Id
  hop : Token → ℕ
  tag : Token → KeepTag r
  edgeIds : Id → Finset ℕ

def localRecord {Id Token : Type u} {r : ℕ}
    (code : Token → ℕ) (memory : Memory Id Token r) (neighbor : Id) (i : Token) :
    NodePayload.Record where
  token := code i
  slot := LocalSlots.rank (memory.edgeIds neighbor) (code i)
  hop := memory.hop i
  residue := (memory.tag i).1.val
  count := (memory.tag i).2.val

def records {Id Token : Type u} [DecidableEq Id] [LinearOrder Token] {r : ℕ}
    (code : Token → ℕ) (memory : Memory Id Token r) (neighbor : Id) : List NodePayload.Record :=
  ((memory.kept.filter fun i => memory.toward i = some neighbor).sort (· ≤ ·)).map
    (localRecord code memory neighbor)

theorem mem_records {Id Token : Type u} [DecidableEq Id] [LinearOrder Token] {r : ℕ}
    (code : Token → ℕ) (memory : Memory Id Token r) (neighbor : Id) (record : NodePayload.Record) :
    record ∈ records code memory neighbor ↔
      ∃ i, i ∈ memory.kept ∧ memory.toward i = some neighbor ∧
        record = localRecord code memory neighbor i := by
  simp only [records,List.mem_map,mem_sort,mem_filter]
  constructor
  · rintro ⟨i,⟨hi,hp⟩,hr⟩
    exact ⟨i,hi,hp,hr.symm⟩
  · rintro ⟨i,hi,hp,hr⟩
    exact ⟨i,⟨hi,hp⟩,hr.symm⟩

def payloadState {Id Token : Type u} [DecidableEq Id] [LinearOrder Token]
    {r : ℕ} (code : Token → ℕ) (k bits cap : ℕ) (view : View Id)
    (memory : Memory Id Token r) (known : Fin k → Option (NodePayload.Value bits)) :
    NodePayload.NodeState Id k bits view where
  records port := records code memory port.val
  cap := cap
  clock := 0
  known := known

noncomputable section

variable {V : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
variable {Remaining : Type u} [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)
variable [LinearOrder (Delivery.Token cfg color)] [DecidableRel cfg.graph.Adj]

local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

variable (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)

abbrev tagCode (i : Successful cfg color trace) : ℕ := Delivery.tokenId cfg color i.val

def projection (tags : V → Successful cfg color trace → KeepTag cfg.r) (v : V) :
    Memory V (Successful cfg color trace) cfg.r where
  kept := (finalizationExecution cfg color trace hpositive (8*cfg.H)).seen v
  toward i := (execution cfg color trace (8*cfg.H)).previous v i.val
  hop i := ((ackExecution cfg color trace hpositive (8*cfg.H)).firstTime v i).getD 0
  tag := tags v
  edgeIds w := ((finalizationExecution cfg color trace hpositive (8*cfg.H)).users s(v,w)).image
    (tagCode cfg color trace)

def MetadataCorrect (tags : V → Successful cfg color trace → KeepTag cfg.r) : Prop :=
  ∀ v i, i ∈ (finalizationExecution cfg color trace hpositive (8*cfg.H)).seen v →
    tags v i = canonicalTag cfg color trace i

theorem edgeIds_eq (tags : V → Successful cfg color trace → KeepTag cfg.r) (v w : V) :
    (projection cfg color trace hpositive tags v).edgeIds w =
      Delivery.edgeIds cfg color trace hpositive s(v,w) := by
  classical
  change ((finalizationExecution cfg color trace hpositive (8*cfg.H)).users s(v,w)).image _ = _
  rw [finalization_edge_users]
  ext code
  simp only [mem_image,mem_filter,kept,mem_univ,true_and,Delivery.edgeIds]
  constructor
  · rintro ⟨i,⟨hi,hedge⟩,hcode⟩
    let j : Delivery.Installed cfg color trace := ⟨i.val,hi,i.property⟩
    exact ⟨j,hedge,hcode⟩
  · rintro ⟨j,hedge,hcode⟩
    exact ⟨installedAsSuccessful cfg color trace j,⟨j.property.1,hedge⟩,hcode⟩

theorem kept_to_installed (i : Successful cfg color trace) (hi : i ∈ kept cfg color trace) :
    ∃ j : Delivery.Installed cfg color trace, installedAsSuccessful cfg color trace j = i := by
  exact ⟨⟨i.val,(mem_filter.mp hi).2,i.property⟩,rfl⟩

theorem local_routes_iff (tags : V → Successful cfg color trace → KeepTag cfg.r)
    (v w : V) (i : Successful cfg color trace) :
    i ∈ (projection cfg color trace hpositive tags v).kept ∧
      (projection cfg color trace hpositive tags v).toward i = some w ↔
    ∃ j : Delivery.Installed cfg color trace,
      installedAsSuccessful cfg color trace j = i ∧
      ∃ hop : Fin (Delivery.installedPath cfg color trace hpositive j).walk.length,
        (Delivery.installedPath cfg color trace hpositive j).walk.getVert hop.val = v ∧
        (Delivery.installedPath cfg color trace hpositive j).walk.getVert (hop.val+1) = w := by
  classical
  constructor
  · rintro ⟨hseen,htoward⟩
    obtain ⟨hkept,hsupport⟩ := (finalization_records cfg color trace hpositive i v).mp hseen
    obtain ⟨j,rfl⟩ := kept_to_installed cfg color trace i hkept
    obtain ⟨hop,hhop,hvertex⟩ := (RouteExecution.mem_support_iff_getVert _ v).mp hsupport
    change hop ≤ (Delivery.installedPath cfg color trace hpositive j).walk.length at hhop
    change (Delivery.installedPath cfg color trace hpositive j).walk.getVert hop = v at hvertex
    have ha := ((Delivery.removed_iff cfg color trace j.val.1).mp j.property.1).1
    have hlt : hop < (Delivery.installedPath cfg color trace hpositive j).walk.length := by
      by_contra hh
      have heq : hop = (Delivery.installedPath cfg color trace hpositive j).walk.length := by omega
      have hv : v = cfg.embed j.val.1.val := by
        rw [heq] at hvertex
        exact hvertex.symm.trans (SimpleGraph.Walk.getVert_length _)
      change (execution cfg color trace (8*cfg.H)).previous v j.val = some w at htoward
      rw [hv,path_origin_previous cfg color trace hpositive ha j.val
        (Delivery.installedPath cfg color trace hpositive j)] at htoward
      cases htoward
    refine ⟨j,rfl,⟨hop,hlt⟩,hvertex,?_⟩
    have hp := path_previous_step cfg color trace hpositive ha j.val
      (Delivery.installedPath cfg color trace hpositive j) hop hlt
    rw [hvertex] at hp
    change (execution cfg color trace (8*cfg.H)).previous v j.val = some w at htoward
    exact Option.some.inj (hp.symm.trans htoward)
  · rintro ⟨j,rfl,hop,hv,hw⟩
    have ha := ((Delivery.removed_iff cfg color trace j.val.1).mp j.property.1).1
    constructor
    · apply (finalization_records cfg color trace hpositive _ v).mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,j.property.1⟩,?_⟩
      rw [← hv]
      exact (Delivery.installedPath cfg color trace hpositive j).walk.getVert_mem_support hop.val
    · change (execution cfg color trace (8*cfg.H)).previous v j.val = some w
      rw [← hv,← hw]
      exact path_previous_step cfg color trace hpositive ha j.val
        (Delivery.installedPath cfg color trace hpositive j) hop.val hop.isLt

theorem localRecord_eq (tags : V → Successful cfg color trace → KeepTag cfg.r)
    (hmeta : MetadataCorrect cfg color trace hpositive tags) (k : ℕ)
    (hop : (Delivery.pathFamily cfg color trace hpositive k).Hop) :
    localRecord (tagCode cfg color trace)
      (projection cfg color trace hpositive tags
        ((Delivery.pathFamily cfg color trace hpositive k).walk hop.1 |>.getVert hop.2.val))
      ((Delivery.pathFamily cfg color trace hpositive k).walk hop.1 |>.getVert (hop.2.val+1))
      (installedAsSuccessful cfg color trace hop.1) =
      NodePayloadDelivery.recordOfHop cfg color trace hpositive k hop := by
  classical
  have hseen : installedAsSuccessful cfg color trace hop.1 ∈
      (finalizationExecution cfg color trace hpositive (8*cfg.H)).seen
        ((Delivery.installedPath cfg color trace hpositive hop.1).walk.getVert hop.2.val) := by
    apply (finalization_records cfg color trace hpositive _ _).mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _,hop.1.property.1⟩,
      (Delivery.installedPath cfg color trace hpositive hop.1).walk.getVert_mem_support hop.2.val⟩
  have htag := hmeta _ _ hseen
  have hfields := canonicalTag_fields cfg color trace (installedAsSuccessful cfg color trace hop.1)
  have htime := installed_hop cfg color trace hpositive hop.1 hop.2.val (Nat.le_of_lt hop.2.isLt)
  have hids := edgeIds_eq cfg color trace hpositive tags
    ((Delivery.installedPath cfg color trace hpositive hop.1).walk.getVert hop.2.val)
    ((Delivery.installedPath cfg color trace hpositive hop.1).walk.getVert (hop.2.val+1))
  unfold localRecord NodePayloadDelivery.recordOfHop
  congr 1
  · exact congrArg (fun users => LocalSlots.rank users (Delivery.tokenId cfg color hop.1.val)) hids
  · exact congrArg (fun t : Option ℕ => t.getD 0) htime
  · exact (congrArg (fun t : KeepTag cfg.r => t.1.val) htag).trans hfields.1
  · exact (congrArg (fun t : KeepTag cfg.r => t.2.val) htag).trans hfields.2

/-- Actual local installation satisfies precisely the record invariant used
by the verified payload program. The metadata premise is the invariant
preserved by every `LocalTaggedProgram.batch`, initialized by
`localTag_from_actual_ACKs`. -/
theorem installed_records (tags : V → Successful cfg color trace → KeepTag cfg.r)
    (hmeta : MetadataCorrect cfg color trace hpositive tags) (k bits : ℕ)
    (known : V → Fin k → Option (NodePayload.Value bits)) :
    NodePayloadDelivery.InstalledRecords cfg color trace hpositive k bits
      (fun v => payloadState (tagCode cfg color trace) k bits cfg.cap
        (Program.view cfg.graph v) (projection cfg color trace hpositive tags v) (known v)) := by
  classical
  intro v port record
  change record ∈ records (tagCode cfg color trace) (projection cfg color trace hpositive tags v) port.val ↔ _
  rw [mem_records]
  constructor
  · rintro ⟨i,hseen,htoward,rfl⟩
    obtain ⟨j,rfl,hop,hv,hw⟩ := (local_routes_iff cfg color trace hpositive tags v port.val i).mp
      ⟨hseen,htoward⟩
    refine ⟨⟨j,hop⟩,hv,hw,?_⟩
    simpa only [Delivery.pathFamily,hv,hw] using
      localRecord_eq cfg color trace hpositive tags hmeta k ⟨j,hop⟩
  · rintro ⟨⟨j,hop⟩,hv,hw,rfl⟩
    dsimp only [Delivery.pathFamily] at hv hw
    have hh := (local_routes_iff cfg color trace hpositive tags v port.val
      (installedAsSuccessful cfg color trace j)).mpr ⟨j,rfl,hop,hv,hw⟩
    refine ⟨installedAsSuccessful cfg color trace j,hh.1,hh.2,?_⟩
    symm
    simpa only [Delivery.pathFamily,hv,hw] using
      localRecord_eq cfg color trace hpositive tags hmeta k ⟨j,hop⟩

end
end Congest.PhaseInstallation
