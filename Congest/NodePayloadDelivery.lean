import Congest.NodePayload

/-!
The exact local route-record invariant for the concrete phase delivery
program. Record membership comes from the preceding ACK/finalization stage;
the conversion from that invariant to physical schedule refinement and
actual payload-buffer delivery is proved here.
-/

namespace Congest.NodePayloadDelivery

open NetworkProgram NodePayload
noncomputable section

universe u
variable {V : Type u} [Fintype V] [LinearOrder V] [LocalSlots.Labeling V]
variable {Remaining : Type*} [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : PhaseKernel.Config V Remaining) (color : Remaining → Bool)
variable [DecidableRel cfg.graph.Adj]
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _
variable (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
variable (k bits : ℕ)

def recordOfHop (hop : (Delivery.pathFamily cfg color trace hpositive k).Hop) : Record where
  token := Delivery.tokenId cfg color hop.1.val
  slot := Delivery.slot cfg color trace hpositive k hop
  hop := hop.2.val
  residue := (Delivery.successEquiv cfg color trace hop.1.val.1
    ⟨hop.1.val.2,hop.1.property.2⟩).val
  count := Delivery.successCount cfg color trace hop.1.val.1

/-- This proposition describes the information actually installed at one
node/port. It contains no precomputed transmission times or packet values. -/
def InstalledRecords (initial : Program.Global cfg.graph (NodeState V k bits)) : Prop :=
  ∀ v (port : Port (Program.view cfg.graph v)) record,
    record ∈ (initial v).records port ↔
      ∃ hop : (Delivery.pathFamily cfg color trace hpositive k).Hop,
        ((Delivery.pathFamily cfg color trace hpositive k).walk hop.1).getVert hop.2.val = v ∧
        ((Delivery.pathFamily cfg color trace hpositive k).walk hop.1).getVert (hop.2.val+1) = port.val ∧
        record = recordOfHop cfg color trace hpositive k hop

theorem records_for (initial : Program.Global cfg.graph (NodeState V k bits))
    (hcap : ∀ v, (initial v).cap = cfg.cap)
    (hinstalled : InstalledRecords cfg color trace hpositive k bits initial) :
    RecordsFor cfg.graph initial (Delivery.transmissions cfg color trace hpositive k) := by
  intro t v port packet
  constructor
  · rintro ⟨record,hrecord,hresidue,htime⟩
    obtain ⟨⟨i,hop⟩,hu,hv,rfl⟩ := (hinstalled v port record).mp hrecord
    refine ⟨i,hop,packet,hresidue,?_,?_⟩
    · simp only [hu,hv]
    · simpa only [atTime,recordOfHop,hcap] using htime
  · rintro ⟨i,hop,p,hpacket,heq,htime⟩
    have hp : packet = p := congrArg (fun m => m.2.2) heq
    subst p
    have hu := (congrArg Prod.fst heq).symm
    have hv := (congrArg (fun m => m.2.1) heq).symm
    refine ⟨recordOfHop cfg color trace hpositive k ⟨i,hop⟩,?_,hpacket,?_⟩
    · exact (hinstalled v port _).mpr ⟨⟨i,hop⟩,hu,hv,rfl⟩
    · simpa only [atTime,recordOfHop,hcap] using htime

theorem directed_capacity (t : ℕ) (u v : V) (p q : Fin k)
    (hp : (u,v,p) ∈ Delivery.transmissions cfg color trace hpositive k t)
    (hq : (u,v,q) ∈ Delivery.transmissions cfg color trace hpositive k t) : p = q :=
  congrArg (fun m => m.2.2)
    (Delivery.transmissions_capacity cfg color trace hpositive k t (u,v,p) (u,v,q) hp hq rfl)

/-- One actual node-local delivery program restores the phase's prior
active set, with the exact original values in every buffer. -/
theorem phase_delivers (initial : Program.Global cfg.graph (NodeState V k bits))
    (payload : Fin k → Value bits) (hcorrect : Correct cfg.graph initial payload)
    (hzero : ∀ v, (initial v).clock = 0) (hcap : ∀ v, (initial v).cap = cfg.cap)
    (hinstalled : InstalledRecords cfg color trace hpositive k bits initial)
    (guess : ℕ) (hk : k ≤ cfg.r*guess)
    (hknown : Hierarchy.AllKnown (↑(cfg.remainingVertices color trace)) Set.univ (Known cfg.graph initial))
    (choices : (run (Id := V) k bits (cfg.cap*(8*cfg.H+16*guess))).Choices) :
    ∀ v ∈ cfg.baseVertices, ∀ packet,
      ((run k bits (cfg.cap*(8*cfg.H+16*guess))).eval cfg.graph initial choices v).known packet =
        some (payload packet) := by
  intro v hv packet
  rw [run_refines cfg.graph initial _ choices]
  have hm := Delivery.runPhase_correct cfg color trace hpositive k guess hk (Known cfg.graph initial)
    hknown v hv packet (Set.mem_univ _)
  change (v,packet) ∈ Communication.knowledge (Known cfg.graph initial)
    (Delivery.transmissions cfg color trace hpositive k) (cfg.cap*(8*cfg.H+16*guess)) at hm
  rw [← execution_knowledge cfg.graph initial hzero _
    (Delivery.transmissions_adj cfg color trace hpositive k)
    (directed_capacity cfg color trace hpositive k)
    (records_for cfg color trace hpositive k bits initial hcap hinstalled)] at hm
  obtain ⟨value,hvalue⟩ := Option.ne_none_iff_exists'.mp hm
  have hc := execution_correct cfg.graph initial payload hcorrect _ v packet value hvalue
  exact hc ▸ hvalue

end
end Congest.NodePayloadDelivery
