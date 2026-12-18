import Congest.PhaseExecution
import Congest.LocalTaggedProgram
import Congest.NodePayloadDelivery

/-!
# Metadata installed by ACK and finalization

Origins compute each path's residue and count from the successful trial IDs
they actually received. The recipe uses a sorted local finite set. Tagged
finalization transports those two bounded integers; the ACK first-arrival
clock supplies the hop distance from blue.
-/

namespace Congest.PhaseMetadata

open Sampling Sampling.Flow.Exits PhaseKernel PhaseExecution Finset

abbrev KeepTag (r : ℕ) := Fin (r+1) × Fin (r+1)

def localTag {r : ℕ} (successes : Finset (Fin r)) (trial : Fin r) : KeepTag r :=
  let hcard : successes.card ≤ r := by simpa using successes.card_le_univ
  (⟨(successes.sort (· ≤ ·)).idxOf trial,
      Nat.lt_succ_of_le ((List.idxOf_le_length).trans (by simpa using hcard))⟩,
    ⟨successes.card,Nat.lt_succ_of_le hcard⟩)

noncomputable section

universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable {Remaining : Type*} [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)
variable [LinearOrder (Delivery.Token cfg color)]

local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

noncomputable def canonicalTag (trace : cfg.Trace color) (i : Successful cfg color trace) : KeepTag cfg.r :=
  localTag (Delivery.successSet cfg color trace i.val.1) i.val.2

theorem canonicalTag_fields (trace : cfg.Trace color) (i : Successful cfg color trace) :
    (canonicalTag cfg color trace i).1.val =
      (Delivery.successEquiv cfg color trace i.val.1 ⟨i.val.2,i.property⟩).val ∧
    (canonicalTag cfg color trace i).2.val = Delivery.successCount cfg color trace i.val.1 := by
  constructor
  · change ((Delivery.successSet cfg color trace i.val.1).sort (· ≤ ·)).idxOf i.val.2 = _
    symm
    exact (Delivery.successSet cfg color trace i.val.1).orderIsoOfFin_symm_apply rfl
      ⟨i.val.2,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
  · rfl

theorem localTag_from_actual_ACKs (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Successful cfg color trace) :
    localTag (actualSuccessSet cfg color trace hpositive i.val.1) i.val.2 = canonicalTag cfg color trace i := by
  rw [actualSuccessSet_eq cfg color trace hpositive haccepted]
  rfl

def installedAsSuccessful (trace : cfg.Trace color) (i : Delivery.Installed cfg color trace) :
    Successful cfg color trace := ⟨i.val,i.property.2⟩

theorem installed_ackData (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (i : Delivery.Installed cfg color trace) :
    ackData cfg color trace hpositive (installedAsSuccessful cfg color trace i) =
      Delivery.installedPath cfg color trace hpositive i := rfl

theorem installed_hop (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (i : Delivery.Installed cfg color trace)
    (hop : ℕ) (hhop : hop ≤ (Delivery.installedPath cfg color trace hpositive i).walk.length) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).firstTime
      ((Delivery.installedPath cfg color trace hpositive i).walk.getVert hop)
      (installedAsSuccessful cfg color trace i) = some hop := by
  exact acknowledgement_hop cfg color trace hpositive
    ((Delivery.removed_iff cfg color trace i.val.1).mp i.property.1).1
    (installedAsSuccessful cfg color trace i) hop hhop

end

end Congest.PhaseMetadata
