import Congest.NodePhaseInvariant
import Congest.NodePhaseProbability
import Congest.ExtendedRoutes

/-!
# Actual local ACK and keep executions on the sampled paths

Small proof-side successful-token types are injected into the fixed token
alphabet used by the node program. This file refines the complete pointer
loops and then the local metadata recipes.
-/

namespace Congest.NodePhaseRoutes

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset LocalTokenRefinement

noncomputable section

universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)

local instance graphDecidable : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

def redId (i : Delivery.Token cfg color) : NodePhase.Token V cfg.r :=
  NodePhase.token (cfg.embed i.1.val) i.2

theorem redId_injective : Function.Injective (redId cfg color) := by
  intro i j h
  have hp := congrArg ofLex h
  change (cfg.embed i.1.val,i.2) = (cfg.embed j.1.val,j.2) at hp
  apply Prod.ext
  · apply Subtype.ext
    exact cfg.embed_injective (congrArg Prod.fst hp)
  · exact congrArg (fun p : V × Fin cfg.r => p.2) hp

variable [LinearOrder (Delivery.Token cfg color)]
variable (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
local instance acceptedDecidable : Decidable (cfg.accepted color trace) := Classical.propDecidable _

def successId (i : Successful cfg color trace) : NodePhase.Token V cfg.r := redId cfg color i.val

theorem successId_injective : Function.Injective (successId cfg color trace) :=
  (redId_injective cfg color).comp Subtype.val_injective

def ackLength (i : Successful cfg color trace) : ℕ :=
  (ackData cfg color trace hpositive i).walk.length

def ackPosition (i : Successful cfg color trace) : ℕ → V :=
  (ackData cfg color trace hpositive i).walk.getVert

def ackTape : WalkExecution.Tape (Successful cfg color trace) V :=
  RouteExecution.tape (ackActive cfg color trace) (ackLength cfg color trace hpositive)
    (ackPosition cfg color trace hpositive)

def ackStart : Successful cfg color trace → Option V :=
  RouteExecution.start (ackActive cfg color trace) (ackPosition cfg color trace hpositive)

def fullAckState (t : ℕ) : WalkExecution.State (NodePhase.Token V cfg.r) V :=
  WalkExecution.capped cfg.cap
    (TokenExtension.extendTape (successId cfg color trace) (ackTape cfg color trace hpositive))
    (TokenExtension.extendStart (successId cfg color trace) (ackStart cfg color trace hpositive)) t

theorem ack_edge_bound : ∀ e, (RouteExecution.edgeUsers (ackActive cfg color trace)
    (ackLength cfg color trace hpositive) (ackPosition cfg color trace hpositive) e).card ≤ cfg.cap := by
  intro e
  exact (card_le_card (RouteExecution.path_edgeUsers_subset (ackActive cfg color trace)
    (fun i => (ackData cfg color trace hpositive i).walk) e)).trans
      (ack_congestion cfg color trace hpositive e)

theorem ack_good : WalkExecution.Good cfg.cap (ackTape cfg color trace hpositive) (8*cfg.H) :=
  RouteExecution.good_of_edgeUsers cfg.cap _ _ _ _ (ack_edge_bound cfg color trace hpositive)

theorem empty_core {I : Type u} [Fintype I] [LinearOrder I]
    (start : I → Option V) :
    Core (WalkExecution.initial start) 0
      (fun v => NodePhase.emptyWalk (univ.filter (fun i => start i = some v))) := by
  constructor <;> intros <;> simp [NodePhase.emptyWalk,WalkExecution.initial]

set_option maxHeartbeats 800000 in
/-- Exact local ACK execution from the two concrete facts supplied by the
random-walk refinement: initial blue residents and immutable predecessors. -/
theorem acknowledgement_core (bits : ℕ) (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
    (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hinitial : ∀ v,
      (if (node v).accepted && (node v).colors.blue then (node v).sample.walk.resident else ∅) =
        univ.filter (fun i => TokenExtension.extendStart (successId cfg color trace)
          (ackStart cfg color trace hpositive) i = some v))
    (hprevious : cfg.accepted color trace → ∀ v (i : Successful cfg color trace),
      (node v).sample.walk.previous (successId cfg color trace i) =
        (execution cfg color trace (8*cfg.H)).previous v i.val)
    (choices : (NodePhase.acknowledgements cfg.r cfg.cap bits (8*cfg.H) encode).Choices) :
    Core (fullAckState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => ((NodePhase.acknowledgements cfg.r cfg.cap bits (8*cfg.H) encode).eval
        cfg.graph node choices v).ack) := by
  let emb := successId cfg color trace
  have hemb := successId_injective cfg color trace
  let active := (ackActive cfg color trace).image emb
  let len := ExtendedRoutes.length emb (ackLength cfg color trace hpositive)
  let pos := ExtendedRoutes.position emb (ackPosition cfg color trace hpositive) cfg.source
  let pointerNode : Global cfg.graph (LocalPointerProgram.Frame V (NodePhase.Token V cfg.r)) :=
    fun v => ⟨(node v).sample.walk.previous,(NodePhase.initializeAck (view cfg.graph v) (node v)).ack⟩
  have hinit : Core (WalkExecution.initial (RouteExecution.start active pos)) 0
      (fun v => (pointerNode v).walk) := by
    have hs := ExtendedRoutes.start_eq emb hemb (ackActive cfg color trace)
      (ackPosition cfg color trace hpositive) cfg.source
    change RouteExecution.start active pos = _ at hs
    rw [hs]
    have hm : (fun v => (pointerNode v).walk) =
        fun v => NodePhase.emptyWalk (univ.filter (fun i => TokenExtension.extendStart emb
          (ackStart cfg color trace hpositive) i = some v)) := by
      funext v
      exact congrArg NodePhase.emptyWalk (hinitial v)
    rw [hm]
    exact empty_core _
  have hbound : ∀ e, (RouteExecution.edgeUsers active len pos e).card ≤ cfg.cap :=
    ExtendedRoutes.edgeUsers_bound emb hemb (ackActive cfg color trace)
      (ackLength cfg color trace hpositive) (ackPosition cfg color trace hpositive)
      cfg.source cfg.cap (ack_edge_bound cfg color trace hpositive)
  have hphys : ∀ j ∈ active, ∀ k < len j, cfg.graph.Adj (pos j k) (pos j (k+1)) := by
    intro j hj k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simp only [len,ExtendedRoutes.length_embed emb hemb] at hk
    simp only [pos,ExtendedRoutes.position_embed emb hemb]
    exact (ackData cfg color trace hpositive i).walk.adj_getVert_succ hk
  have hptr : ∀ j ∈ active, ∀ k ≤ len j,
      (pointerNode (pos j k)).pointer j = if k < len j then some (pos j (k+1)) else none := by
    intro j hj k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have ha : cfg.accepted color trace := by
      by_contra ha
      simp [ackActive,ha] at hi
    simp only [len,ExtendedRoutes.length_embed emb hemb] at hk ⊢
    simp only [pos,ExtendedRoutes.position_embed emb hemb,pointerNode]
    rw [hprevious ha]
    simp only [ExtendedRoutes.position_embed emb hemb]
    by_cases hlt : k < ackLength cfg color trace hpositive i
    · rw [if_pos hlt]
      exact path_previous_step cfg color trace hpositive ha i.val (ackData cfg color trace hpositive i) k hlt
    · have heq : k = ackLength cfg color trace hpositive i := by omega
      subst k
      rw [if_neg (Nat.lt_irrefl _)]
      change (execution cfg color trace (8*cfg.H)).previous
        ((ackData cfg color trace hpositive i).walk.getVert (ackData cfg color trace hpositive i).walk.length) i.val = none
      rw [SimpleGraph.Walk.getVert_length]
      exact path_origin_previous cfg color trace hpositive ha i.val (ackData cfg color trace hpositive i)
  let ptrChoices := unframeChoices (NodePhase.State V cfg.r)
    (LocalPointerProgram.run cfg.cap bits (8*cfg.H) encode) choices.2.2.1
  have hc := LocalPointerProgram.run_paths cfg.graph cfg.cap bits (8*cfg.H) encode
    active len pos pointerNode hinit hbound hphys hptr ptrChoices
  have ht := ExtendedRoutes.tape_eq emb hemb (ackActive cfg color trace)
    (ackLength cfg color trace hpositive) (ackPosition cfg color trace hpositive) cfg.source
  have hs := ExtendedRoutes.start_eq emb hemb (ackActive cfg color trace)
    (ackPosition cfg color trace hpositive) cfg.source
  change RouteExecution.tape active len pos = _ at ht
  change RouteExecution.start active pos = _ at hs
  rw [ht,hs] at hc
  simpa only [NodePhase.acknowledgements,eval_seq,eval_local,eval_focus,
    NodePhase.initializeAck,fullAckState,ackTape,ackStart,pointerNode,ptrChoices,emb] using hc

theorem ack_location (i : Successful cfg color trace) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).location i =
      if cfg.accepted color trace then some (cfg.embed i.val.1.val) else none := by
  by_cases ha : cfg.accepted color trace
  · simp only [if_pos ha]
    exact acknowledgements_delivered cfg color trace hpositive ha i
  · simp only [if_neg ha]
    change (WalkExecution.capped cfg.cap (ackTape cfg color trace hpositive)
      (ackStart cfg color trace hpositive) (8*cfg.H)).location i = none
    rw [WalkExecution.capped_eq_unlimited_of_good cfg.cap _ _ (8*cfg.H)
      (ack_good cfg color trace hpositive) _ le_rfl,WalkExecution.unlimited_location]
    exact RouteExecution.idealPosition_inactive (ackActive cfg color trace) _ _ i
      (by simp [ackActive,ha]) _

theorem fullAck_present : (fullAckState cfg color trace hpositive (8*cfg.H)).present = univ := by
  rw [fullAckState,WalkExecution.capped_eq_unlimited_of_good cfg.cap _ _ (8*cfg.H)
    ((TokenExtension.good_iff (successId cfg color trace) (successId_injective cfg color trace)
      cfg.cap (ackTape cfg color trace hpositive) (8*cfg.H)).mpr (ack_good cfg color trace hpositive))
    _ le_rfl,WalkExecution.unlimited_present]

theorem ack_resident_image (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hcore : Core (fullAckState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => (node v).ack)) (v : V) :
    (node v).ack.resident = if cfg.accepted color trace then
      (univ.filter (fun i : Successful cfg color trace => cfg.embed i.val.1.val = v)).image
        (successId cfg color trace) else ∅ := by
  rw [hcore.resident v,fullAck_present cfg color trace hpositive]
  change TokenExtension.residents (fullAckState cfg color trace hpositive (8*cfg.H)) v = _
  have hh := TokenExtension.capped_residents_image (successId cfg color trace)
    (successId_injective cfg color trace) cfg.cap (ackTape cfg color trace hpositive)
    (ackStart cfg color trace hpositive) (8*cfg.H) (ack_good cfg color trace hpositive)
    (8*cfg.H) le_rfl v
  have hloc (i : Successful cfg color trace) :
      (WalkExecution.capped cfg.cap (ackTape cfg color trace hpositive)
        (ackStart cfg color trace hpositive) (8*cfg.H)).location i =
        if cfg.accepted color trace then some (cfg.embed i.val.1.val) else none :=
    ack_location cfg color trace hpositive i
  unfold fullAckState
  unfold TokenExtension.residents at hh ⊢
  have hhmem (j : NodePhase.Token V cfg.r) := congrArg (fun s : Finset (NodePhase.Token V cfg.r) => j ∈ s) hh
  ext j
  have hj := hhmem j
  simp only [mem_filter,mem_univ,true_and,mem_image] at hj ⊢
  rw [hj]
  by_cases ha : cfg.accepted color trace <;>
    simp [TokenExtension.residents,hloc,ha]

theorem ack_previous (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hcore : Core (fullAckState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => (node v).ack)) (v : V) (i : Successful cfg color trace) :
    (node v).ack.previous (successId cfg color trace i) =
      (ackExecution cfg color trace hpositive (8*cfg.H)).previous v i := by
  rw [hcore.previous v]
  exact TokenExtension.capped_previous_embed (successId cfg color trace)
    (successId_injective cfg color trace) cfg.cap (ackTape cfg color trace hpositive)
    (ackStart cfg color trace hpositive) (8*cfg.H) (ack_good cfg color trace hpositive)
    (8*cfg.H) le_rfl v i

theorem ack_stamp (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hcore : Core (fullAckState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => (node v).ack)) (v : V) (i : Successful cfg color trace) :
    (node v).ack.stamp (successId cfg color trace i) =
      (ackExecution cfg color trace hpositive (8*cfg.H)).firstTime v i := by
  rw [hcore.stamp v]
  exact TokenExtension.capped_firstTime_embed (successId cfg color trace)
    (successId_injective cfg color trace) cfg.cap (ackTape cfg color trace hpositive)
    (ackStart cfg color trace hpositive) (8*cfg.H) (ack_good cfg color trace hpositive)
    (8*cfg.H) le_rfl v i

def keepLength (i : Successful cfg color trace) : ℕ :=
  (ackData cfg color trace hpositive i).walk.reverse.length

def keepPosition (i : Successful cfg color trace) : ℕ → V :=
  (ackData cfg color trace hpositive i).walk.reverse.getVert

def keepTape : WalkExecution.Tape (Successful cfg color trace) V :=
  RouteExecution.tape (kept cfg color trace) (keepLength cfg color trace hpositive)
    (keepPosition cfg color trace hpositive)

def keepStart : Successful cfg color trace → Option V :=
  RouteExecution.start (kept cfg color trace) (keepPosition cfg color trace hpositive)

def fullKeepState (t : ℕ) : WalkExecution.State (NodePhase.Token V cfg.r) V :=
  WalkExecution.capped cfg.cap
    (TokenExtension.extendTape (successId cfg color trace) (keepTape cfg color trace hpositive))
    (TokenExtension.extendStart (successId cfg color trace) (keepStart cfg color trace hpositive)) t

theorem keep_edge_bound : ∀ e, (RouteExecution.edgeUsers (kept cfg color trace)
    (keepLength cfg color trace hpositive) (keepPosition cfg color trace hpositive) e).card ≤ cfg.cap := by
  intro e
  exact (card_le_card (RouteExecution.path_edgeUsers_subset (kept cfg color trace)
    (fun i => (ackData cfg color trace hpositive i).walk.reverse) e)).trans
    ((card_le_card (RouteExecution.reverse_pathUsers_subset (ackActive cfg color trace)
      (kept cfg color trace) (kept_subset_ackActive cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk) e)).trans
        (ack_congestion cfg color trace hpositive e))

theorem keep_good : WalkExecution.Good cfg.cap (keepTape cfg color trace hpositive) (8*cfg.H) :=
  RouteExecution.good_of_edgeUsers cfg.cap _ _ _ _ (keep_edge_bound cfg color trace hpositive)

theorem ack_blue_previous (i : Successful cfg color trace) (hi : i ∈ kept cfg color trace) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).previous
      (ackData cfg color trace hpositive i).finish.val i = none := by
  change (WalkExecution.capped cfg.cap (ackTape cfg color trace hpositive)
    (ackStart cfg color trace hpositive) (8*cfg.H)).previous _ i = none
  rw [WalkExecution.capped_eq_unlimited_of_good cfg.cap _ _ (8*cfg.H)
    (ack_good cfg color trace hpositive) _ le_rfl]
  apply WalkExecution.unlimited_previous_origin
  have ha := kept_subset_ackActive cfg color trace hi
  simp [ackStart,RouteExecution.start,ha,ackPosition]

set_option maxHeartbeats 800000 in
/-- Tagged finalization executes the reverse paths using the ACK's stored
forward pointers and preserves its actual clock/identifier records. -/
theorem finalization_core (bits tagBits : ℕ)
    (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
    (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
    (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hinitial : ∀ v,
      (NodePhase.initializeKeep (view cfg.graph v) (node v)).keep.transport.resident =
        univ.filter (fun i => TokenExtension.extendStart (successId cfg color trace)
          (keepStart cfg color trace hpositive) i = some v))
    (hprevious : ∀ v (i : Successful cfg color trace),
      (node v).ack.previous (successId cfg color trace i) =
        (ackExecution cfg color trace hpositive (8*cfg.H)).previous v i)
    (choices : (NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).Choices) :
    Core (fullKeepState cfg color trace hpositive (8*cfg.H)) (8*cfg.H)
      (fun v => ((NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode).eval
        cfg.graph node choices v).keep.transport) := by
  let emb := successId cfg color trace
  have hemb := successId_injective cfg color trace
  let active := (kept cfg color trace).image emb
  let len := ExtendedRoutes.length emb (keepLength cfg color trace hpositive)
  let pos := ExtendedRoutes.position emb (keepPosition cfg color trace hpositive) cfg.source
  let pointerNode : Global cfg.graph
      (LocalTaggedPointerProgram.Frame V (NodePhase.Token V cfg.r) (NodePhase.Tag cfg.r)) :=
    fun v => ⟨(node v).ack.previous,(NodePhase.initializeKeep (view cfg.graph v) (node v)).keep⟩
  have hinit : Core (WalkExecution.initial (RouteExecution.start active pos)) 0
      (fun v => (pointerNode v).tagged.transport) := by
    have hs := ExtendedRoutes.start_eq emb hemb (kept cfg color trace)
      (keepPosition cfg color trace hpositive) cfg.source
    change RouteExecution.start active pos = _ at hs
    rw [hs]
    have hm : (fun v => (pointerNode v).tagged.transport) =
        fun v => NodePhase.emptyWalk (univ.filter (fun i => TokenExtension.extendStart emb
          (keepStart cfg color trace hpositive) i = some v)) := by
      funext v
      exact congrArg NodePhase.emptyWalk (hinitial v)
    rw [hm]
    exact empty_core _
  have hbound : ∀ e, (RouteExecution.edgeUsers active len pos e).card ≤ cfg.cap :=
    ExtendedRoutes.edgeUsers_bound emb hemb (kept cfg color trace)
      (keepLength cfg color trace hpositive) (keepPosition cfg color trace hpositive)
      cfg.source cfg.cap (keep_edge_bound cfg color trace hpositive)
  have hphys : ∀ j ∈ active, ∀ k < len j, cfg.graph.Adj (pos j k) (pos j (k+1)) := by
    intro j hj k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simp only [len,ExtendedRoutes.length_embed emb hemb] at hk
    simp only [pos,ExtendedRoutes.position_embed emb hemb]
    exact (ackData cfg color trace hpositive i).walk.reverse.adj_getVert_succ hk
  have hptr : ∀ j ∈ active, ∀ k ≤ len j,
      (pointerNode (pos j k)).pointer j = if k < len j then some (pos j (k+1)) else none := by
    intro j hj k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simp only [len,ExtendedRoutes.length_embed emb hemb] at hk ⊢
    simp only [pos,ExtendedRoutes.position_embed emb hemb,pointerNode]
    rw [hprevious]
    simp only [ExtendedRoutes.position_embed emb hemb]
    by_cases hlt : k < keepLength cfg color trace hpositive i
    · rw [if_pos hlt]
      exact finalization_uses_ack_pointer cfg color trace hpositive i hi k
        (by simpa [keepLength] using hlt)
    · have heq : k = keepLength cfg color trace hpositive i := by omega
      subst k
      rw [if_neg (Nat.lt_irrefl _)]
      change (ackExecution cfg color trace hpositive (8*cfg.H)).previous
        ((ackData cfg color trace hpositive i).walk.reverse.getVert
          (ackData cfg color trace hpositive i).walk.reverse.length) i = none
      rw [SimpleGraph.Walk.getVert_length]
      exact ack_blue_previous cfg color trace hpositive i hi
  let ptrChoices := unframeChoices (NodePhase.State V cfg.r)
    (LocalTaggedPointerProgram.run cfg.cap tagBits (8*cfg.H) tagEncode) choices.2.2.1
  have hc := LocalTaggedPointerProgram.run_paths cfg.graph cfg.cap bits tagBits (8*cfg.H)
    encode tagEncode active len pos pointerNode hinit hbound hphys hptr ptrChoices
  have ht := ExtendedRoutes.tape_eq emb hemb (kept cfg color trace)
    (keepLength cfg color trace hpositive) (keepPosition cfg color trace hpositive) cfg.source
  have hs := ExtendedRoutes.start_eq emb hemb (kept cfg color trace)
    (keepPosition cfg color trace hpositive) cfg.source
  change RouteExecution.tape active len pos = _ at ht
  change RouteExecution.start active pos = _ at hs
  rw [ht,hs] at hc
  simpa only [NodePhase.finalization,eval_seq,eval_local,eval_focus,
    NodePhase.initializeKeep,fullKeepState,keepTape,keepStart,pointerNode,ptrChoices,emb] using hc

end
end Congest.NodePhaseRoutes
