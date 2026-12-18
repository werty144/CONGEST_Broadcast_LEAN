import Congest.PhaseInstallation

/-!
Local payload records are independent of the proof-side token type. The
token injection preserves record fields and membership even when sorting
orders on the small and full wire alphabets differ.
-/

namespace Congest.InstallationTransport

open NetworkProgram PhaseInstallation

universe u
variable {Id Small Big : Type u} [DecidableEq Id] [LinearOrder Small] [LinearOrder Big]
variable {r : ℕ}
variable (embed : Small → Big) (codeSmall : Small → ℕ) (codeBig : Big → ℕ)
variable (small : PhaseInstallation.Memory Id Small r) (big : PhaseInstallation.Memory Id Big r)

/-- The data fields of a route record are preserved by token transport.
Ordering the token alphabets is irrelevant to this pointwise identity. -/
theorem localRecord_eq
    (hcode : ∀ i, codeBig (embed i) = codeSmall i)
    (hhop : ∀ i ∈ small.kept, big.hop (embed i) = small.hop i)
    (htag : ∀ i ∈ small.kept, big.tag (embed i) = small.tag i)
    (hids : ∀ neighbor, big.edgeIds neighbor = small.edgeIds neighbor)
    (i : Small) (hi : i ∈ small.kept) (neighbor : Id) :
    PhaseInstallation.localRecord codeBig big neighbor (embed i) =
      PhaseInstallation.localRecord codeSmall small neighbor i := by
  simp only [PhaseInstallation.localRecord, hcode, hhop i hi, htag i hi, hids]

/-- The actual locally sorted record lists have precisely the same
membership after successful tokens are embedded into the full wire type.
No order-preservation assumption on the embedding is needed. -/
theorem records_membership
    (hkept : big.kept = small.kept.image embed)
    (hcode : ∀ i, codeBig (embed i) = codeSmall i)
    (htoward : ∀ i ∈ small.kept, big.toward (embed i) = small.toward i)
    (hhop : ∀ i ∈ small.kept, big.hop (embed i) = small.hop i)
    (htag : ∀ i ∈ small.kept, big.tag (embed i) = small.tag i)
    (hids : ∀ neighbor, big.edgeIds neighbor = small.edgeIds neighbor)
    (neighbor : Id) (record : NodePayload.Record) :
    record ∈ PhaseInstallation.records codeBig big neighbor ↔
      record ∈ PhaseInstallation.records codeSmall small neighbor := by
  rw [PhaseInstallation.mem_records, PhaseInstallation.mem_records]
  constructor
  · rintro ⟨j,hj,ht,hr⟩
    rw [hkept] at hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi,(htoward i hi).symm.trans ht,
      hr.trans (localRecord_eq embed codeSmall codeBig small big hcode hhop htag hids i hi neighbor)⟩
  · rintro ⟨i,hi,ht,hr⟩
    refine ⟨embed i,?_,(htoward i hi).trans ht,?_⟩
    · rw [hkept]
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · exact hr.trans (localRecord_eq embed codeSmall codeBig small big hcode hhop htag hids i hi neighbor).symm

noncomputable section Payload

variable {V : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
variable {Remaining : Type*} [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : PhaseKernel.Config V Remaining) (color : Remaining → Bool)
variable [DecidableRel cfg.graph.Adj]

local instance blueMembership : DecidablePred (fun v => v ∈ cfg.blue color) :=
  fun _ => Classical.propDecidable _

variable (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
variable (k bits : ℕ)

/-- The payload interpreter's complete route-record contract transfers
through per-port membership equality. No list-order equality is required. -/
theorem installedRecords_congr
    (smallState bigState : Program.Global cfg.graph (NodePayload.NodeState V k bits))
    (hrecords : ∀ v port record, record ∈ (bigState v).records port ↔
      record ∈ (smallState v).records port) :
    NodePayloadDelivery.InstalledRecords cfg color trace hpositive k bits bigState ↔
      NodePayloadDelivery.InstalledRecords cfg color trace hpositive k bits smallState := by
  constructor
  · intro hsmall v port record
    exact (hrecords v port record).symm.trans (hsmall v port record)
  · intro hbig v port record
    exact (hrecords v port record).trans (hbig v port record)

end Payload
end Congest.InstallationTransport
