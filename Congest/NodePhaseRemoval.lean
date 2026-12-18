import Congest.NodePhaseProbability
import Congest.PhaseMetadata

/-! Exact local threshold and tag computations from received ACK tokens. -/

namespace Congest.NodePhaseRemoval

open NetworkProgram NetworkProgram.Program NodePhase PhaseExecution Sampling.Flow.Exits
open scoped BigOperators

noncomputable section

universe u v
variable {Vertex : Type u} {Remaining : Type v}
variable [Fintype Vertex] [LinearOrder Vertex] [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : PhaseKernel.Config Vertex Remaining) (color : Remaining → Bool)
variable (trace : cfg.Trace color)

local instance graphDecidable : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance acceptedDecidable : Decidable (cfg.accepted color trace) := Classical.propDecidable _

def wire (i : Successful cfg color trace) : NodePhase.Token Vertex cfg.r :=
  NodePhase.token (cfg.embed i.val.1.val) i.val.2

theorem wire_injective : Function.Injective (wire cfg color trace) := by
  intro i j hij
  apply Subtype.ext
  have h := congrArg ofLex hij
  change (cfg.embed i.val.1.val, i.val.2) = (cfg.embed j.val.1.val, j.val.2) at h
  apply Prod.ext
  · exact Subtype.ext (cfg.embed_injective (congrArg Prod.fst h))
  · exact congrArg (fun p : Vertex × Fin cfg.r => p.2) h

def ackResidents (v : Vertex) : Finset (NodePhase.Token Vertex cfg.r) :=
  if cfg.accepted color trace then
    (Finset.univ.filter (fun i : Successful cfg color trace => cfg.embed i.val.1.val = v)).image
      (wire cfg color trace)
  else ∅

theorem mem_ackResidents (i : Successful cfg color trace) (v : Vertex) :
    wire cfg color trace i ∈ ackResidents cfg color trace v ↔
      cfg.accepted color trace ∧ cfg.embed i.val.1.val = v := by
  by_cases ha : cfg.accepted color trace
  · simp only [ackResidents, ha, if_true, true_and, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ]
    constructor
    · rintro ⟨j,hj,heq⟩
      have hji := wire_injective cfg color trace heq
      simpa only [hji] using hj
    · intro hv
      exact ⟨i,hv,rfl⟩
  · simp [ackResidents, ha]

variable (memory : Vertex → NodePhase.Memory Vertex cfg.r)

/-- ACK residents contain precisely the successful trial IDs returned to
their own origins; the local finite-set operation recovers the success set. -/
theorem localSuccesses_eq
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (o : PhaseKernel.Config.RedOrigin color) :
    NodePhase.localSuccesses (view cfg.graph (cfg.embed o.val)) (memory (cfg.embed o.val)) =
      if cfg.accepted color trace then Delivery.successSet cfg color trace o else ∅ := by
  by_cases ha : cfg.accepted color trace
  · rw [if_pos ha]
    ext j
    simp only [NodePhase.localSuccesses, hresident, ackResidents, if_pos ha,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Delivery.successSet]
    constructor
    · rintro ⟨token,⟨⟨i,hi,rfl⟩,horigin⟩,htrial⟩
      have ho : i.val.1 = o := Subtype.ext (cfg.embed_injective hi)
      have ht : i.val.2 = j := htrial
      have he : i.val = (o,j) := Prod.ext ho ht
      simpa only [he] using i.property
    · intro hj
      let i : Successful cfg color trace := ⟨(o,j),hj⟩
      exact ⟨wire cfg color trace i,⟨⟨i,rfl,rfl⟩,rfl⟩,rfl⟩
  · simp [NodePhase.localSuccesses, hresident, ackResidents, ha]

theorem localTag_eq
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (ha : cfg.accepted color trace) (i : Successful cfg color trace) :
    PhaseMetadata.localTag
      (NodePhase.localSuccesses (view cfg.graph (cfg.embed i.val.1.val))
        (memory (cfg.embed i.val.1.val))) (NodePhase.trial (wire cfg color trace i)) =
      PhaseMetadata.canonicalTag cfg color trace i := by
  rw [localSuccesses_eq cfg color trace memory hresident, if_pos ha]
  rfl

theorem removed_iff_count (o : PhaseKernel.Config.RedOrigin color) :
    o.val ∈ cfg.removedOrigins color trace ↔
      cfg.accepted color trace ∧ cfg.r ≤ 16 * (Delivery.successSet cfg color trace o).card := by
  rw [Delivery.removed_iff, Delivery.successes_eq_count]
  unfold Delivery.successCount
  constructor
  · rintro ⟨ha,hr⟩
    refine ⟨ha,?_⟩
    have hx : (cfg.r : ℝ) ≤ 16 * ((Delivery.successSet cfg color trace o).card : ℝ) := by linarith
    exact_mod_cast hx
  · rintro ⟨ha,hr⟩
    refine ⟨ha,?_⟩
    have hx : (cfg.r : ℝ) ≤ 16 * ((Delivery.successSet cfg color trace o).card : ℝ) := by exact_mod_cast hr
    linarith

theorem remove_at
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace))
    (o : PhaseKernel.Config.RedOrigin color) :
    NodePhase.remove (view cfg.graph (cfg.embed o.val)) (memory (cfg.embed o.val)) = true ↔
      o.val ∈ cfg.removedOrigins color trace := by
  have hred : cfg.embed o.val ∈ Phase.red cfg.embed color := ⟨o.val,rfl,o.property⟩
  rw [removed_iff_count]
  simp only [NodePhase.remove, haccepted, hcolors, NodePhaseProbability.colorsFrom,
    hred, decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    localSuccesses_eq cfg color trace memory hresident]
  by_cases ha : cfg.accepted color trace <;> simp [ha]

theorem remove_iff
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace)) (v : Vertex) :
    NodePhase.remove (view cfg.graph v) (memory v) = true ↔
      ∃ o ∈ cfg.removedOrigins color trace, cfg.embed o = v := by
  constructor
  · intro hr
    have hred : v ∈ cfg.red color := by
      have h : (memory v).colors.red = true := by
        have h' : ((memory v).accepted = true ∧ (memory v).colors.red = true) ∧
            decide (cfg.r ≤ 16 * (NodePhase.localSuccesses (view cfg.graph v) (memory v)).card) = true := by
          simpa only [NodePhase.remove, Bool.and_eq_true] using hr
        exact h'.1.2
      simpa only [hcolors, NodePhaseProbability.colorsFrom, decide_eq_true_eq] using h
    obtain ⟨o,ho,hcolor⟩ := hred
    subst v
    exact ⟨o,(remove_at cfg color trace memory hresident hcolors haccepted ⟨o,hcolor⟩).mp hr,rfl⟩
  · rintro ⟨o,ho,rfl⟩
    obtain ⟨red,_,heq⟩ := Finset.mem_map.mp ho
    have hor : red.val = o := heq
    subst o
    exact (remove_at cfg color trace memory hresident hcolors haccepted red).mpr ho

/-- The status published after the local threshold update is exactly the
canonical next remaining set, including the source. -/
theorem nextStatus_member
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace)) (v : Vertex) :
    (NodePhase.nextStatus (NodePhase.initializeKeep (view cfg.graph v) (memory v))).member =
      decide (v ∈ cfg.remainingVertices color trace) := by
  apply Bool.eq_iff_iff.mpr
  simp only [NodePhase.nextStatus, NodePhase.initializeKeep, hcolors,
    NodePhaseProbability.colorsFrom, NodePhaseProbability.statusFrom,
    Bool.and_eq_true, Bool.not_eq_true_eq_eq_false, decide_eq_true_eq,
    Bool.eq_false_iff]
  have hremove := remove_iff cfg color trace memory hresident hcolors haccepted v
  simp only [PhaseKernel.Config.remainingVertices, Finset.mem_insert, Finset.mem_map,
    PhaseKernel.Config.remainingOrigins, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hs | ⟨o,ho⟩,hn⟩
    · exact Or.inl hs
    · exact Or.inr ⟨o,fun hr => hn (hremove.mpr ⟨o,hr,ho⟩),ho⟩
  · rintro (hs | ⟨o,ho,hv⟩)
    · refine ⟨Or.inl hs,?_⟩
      intro hr
      obtain ⟨o,_,ho⟩ := hremove.mp hr
      exact cfg.source_outside o (ho.trans hs)
    · refine ⟨Or.inr ⟨o,hv⟩,?_⟩
      intro hr
      obtain ⟨p,hp,hpv⟩ := hremove.mp hr
      have hpEq := cfg.embed_injective (hpv.trans hv.symm)
      subst p
      exact ho hp

theorem nextStatus_eq
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace)) (v : Vertex) :
    NodePhase.nextStatus (NodePhase.initializeKeep (view cfg.graph v) (memory v)) =
      (⟨decide (v ∈ cfg.remainingVertices color trace),decide (v = cfg.source)⟩ : NodePhase.Status Vertex) := by
  have hm := nextStatus_member cfg color trace memory hresident hcolors haccepted v
  have hs : (NodePhase.nextStatus (NodePhase.initializeKeep (view cfg.graph v) (memory v))).source =
      decide (v = cfg.source) := by simp only [NodePhase.nextStatus, NodePhase.initializeKeep, hcolors,
        NodePhaseProbability.colorsFrom, NodePhaseProbability.statusFrom]
  cases h : NodePhase.nextStatus (NodePhase.initializeKeep (view cfg.graph v) (memory v))
  simp only [h] at hm hs
  cases hm
  cases hs
  rfl

theorem initializeKeep_residents
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace)) (v : Vertex) :
    (NodePhase.initializeKeep (view cfg.graph v) (memory v)).keep.transport.resident =
      ((PhaseExecution.kept cfg color trace).filter
        (fun i => cfg.embed i.val.1.val = v)).image (wire cfg color trace) := by
  change (if NodePhase.remove (view cfg.graph v) (memory v) then
    (memory v).ack.resident.filter (fun i => NodePhase.origin i = v) else ∅) = _
  by_cases hr : NodePhase.remove (view cfg.graph v) (memory v) = true
  · rw [if_pos hr]
    have ha : cfg.accepted color trace := by
      have hh := hr
      simp only [NodePhase.remove, haccepted, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hh.1.1
    rw [hresident, ackResidents, if_pos ha]
    ext token
    constructor
    · intro ht
      obtain ⟨himage,_⟩ := Finset.mem_filter.mp ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp himage
      have hiv := (Finset.mem_filter.mp hi).2
      have hri : NodePhase.remove (view cfg.graph (cfg.embed i.val.1.val))
          (memory (cfg.embed i.val.1.val)) = true := by simpa only [hiv] using hr
      have hiRemoved := (remove_at cfg color trace memory hresident hcolors haccepted i.val.1).mp hri
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiRemoved⟩,hiv⟩,rfl⟩
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      have hiv := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiv⟩,rfl⟩,hiv⟩
  · rw [if_neg hr]
    apply Eq.symm
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro token ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have hiv := (Finset.mem_filter.mp hi).2
    have hiRemoved := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hri := (remove_at cfg color trace memory hresident hcolors haccepted i.val.1).mpr hiRemoved
    exact hr (by simpa only [hiv] using hri)

theorem initializeKeep_seen
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace)) (v : Vertex) :
    (NodePhase.initializeKeep (view cfg.graph v) (memory v)).keep.transport.seen =
      ((PhaseExecution.kept cfg color trace).filter
        (fun i => cfg.embed i.val.1.val = v)).image (wire cfg color trace) :=
  initializeKeep_residents cfg color trace memory hresident hcolors haccepted v

theorem initializeKeep_tag
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (ha : cfg.accepted color trace) (i : Successful cfg color trace) :
    (NodePhase.initializeKeep (view cfg.graph (cfg.embed i.val.1.val))
      (memory (cfg.embed i.val.1.val))).keep.value (wire cfg color trace i) =
      (⟨PhaseMetadata.canonicalTag cfg color trace i⟩ : NodePhase.Tag cfg.r) := by
  apply ULift.ext
  exact localTag_eq cfg color trace memory hresident ha i

theorem initializeKeep_resident_tag
    (hresident : ∀ v, (memory v).ack.resident = ackResidents cfg color trace v)
    (hcolors : ∀ v, (memory v).colors = NodePhaseProbability.colorsFrom cfg.source cfg.embed color v)
    (haccepted : ∀ v, (memory v).accepted = decide (cfg.accepted color trace))
    (v : Vertex) (i : Successful cfg color trace)
    (hi : wire cfg color trace i ∈
      (NodePhase.initializeKeep (view cfg.graph v) (memory v)).keep.transport.resident) :
    (NodePhase.initializeKeep (view cfg.graph v) (memory v)).keep.value (wire cfg color trace i) =
      (⟨PhaseMetadata.canonicalTag cfg color trace i⟩ : NodePhase.Tag cfg.r) := by
  rw [initializeKeep_residents cfg color trace memory hresident hcolors haccepted] at hi
  obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
  have heq := wire_injective cfg color trace hji
  subst j
  obtain ⟨hkept,hv⟩ := Finset.mem_filter.mp hj
  have hrem := (Finset.mem_filter.mp hkept).2
  have ha := ((Delivery.removed_iff cfg color trace i.val.1).mp hrem).1
  subst v
  exact initializeKeep_tag cfg color trace memory hresident ha i

end
end Congest.NodePhaseRemoval
