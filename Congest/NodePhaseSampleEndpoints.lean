import Congest.NodePhaseSample
import Congest.BooleanFlood

/-! Exact blue-endpoint records needed to initialize every actual ACK. -/

namespace Congest.NodePhaseSample

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset LocalTokenRefinement NodePhaseFlow
noncomputable section
set_option maxHeartbeats 800000

universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)
variable [LinearOrder (Delivery.Token cfg color)]
attribute [local instance] graphAdj blueMembership
local instance acceptedDecidable (sample : cfg.Trace color) : Decidable (cfg.accepted color sample) :=
  Classical.propDecidable _

theorem success_final_state (tr : cfg.Trace color) (hp : 0 < cfg.law.weight ⟨color,tr⟩)
    (i : Successful cfg color tr) :
    tr i.val (Fin.last (8*cfg.H)) = .inr (some (ackData cfg color tr hp i).finish) := by
  let p := ackData cfg color tr hp i
  have ht := TracePaths.terminal_persists (cfg.exits color) (TracePaths.stateAt (tr i.val))
    (8*cfg.H) p.firstBlueTime (8*cfg.H)
    (TracePaths.positive_at_step (cfg.exits color) (cfg.initial color i.val) (8*cfg.H) (tr i.val)
      (Delivery.token_positive cfg color tr hp i.val)) p.firstBlueTime_le le_rfl (some p.finish) p.trace_finish
  simpa only [TracePaths.at_last] using ht

variable (bits : ℕ) (encode : WireToken cfg ↪ Fin (2^bits))
variable (births : Births cfg) (choices : WalkChoices cfg bits encode)
variable (hbirths : 0 < (birthLaw cfg color).weight births)
variable (hchoices : 0 < (walkLaw cfg color bits encode births).weight choices)

local notation "tr" => trace cfg color bits encode births choices
local notation "hp" => phase_positive cfg color bits encode births choices hbirths hchoices

theorem final_blue_iff (i : Delivery.Token cfg color) (b : FlowBridge.Blue (cfg.blue color)) :
    tr i (Fin.last (8*cfg.H)) = .inr (some b) ↔
      history cfg color bits encode births choices (Fin.last (8*cfg.H)) (redId cfg color i) = some b.val := by
  constructor
  · intro h
    have hh := congrArg (NodeFlow.physicalState (cfg.blue color)) h
    change NodeFlow.physicalState (cfg.blue color) (StateTransport.labelState (cfg.blue color)
      (history cfg color bits encode births choices (Fin.last (8*cfg.H)) (redId cfg color i))) = some b.val at hh
    rw [StateTransport.physical_label] at hh
    exact hh
  · intro h
    change StateTransport.labelState (cfg.blue color)
      (history cfg color bits encode births choices (Fin.last (8*cfg.H)) (redId cfg color i)) = _
    rw [h]
    exact StateTransport.label_physical (cfg.blue color) (.inr (some b))

include hbirths hchoices in
theorem blue_resident (haccepted : cfg.accepted color tr) (v : V) (hv : v ∈ cfg.blue color)
    (i : WireToken cfg) :
    i ∈ (walked cfg color bits encode births choices v).sample.walk.resident ↔
      history cfg color bits encode births choices (Fin.last (8*cfg.H)) i = some v := by
  have ha : LocalTokenRun.Accepted cfg.graph cfg.cap
      (fun v => (walked cfg color bits encode births choices v).sample) :=
    (local_acceptance cfg color bits encode births choices hbirths hchoices).mpr haccepted
  exact LocalTokenBlue.resident_iff_ghost_of_positive cfg.graph (initial cfg color births)
    cfg.cap bits (8*cfg.H) encode (fun v => (created cfg color births v).sample)
    (created_core cfg color births) (created_stopped cfg color births) (policy_support cfg color)
    choices hchoices ha v (by simpa only [created_blue,StateTransport.blueBool,decide_eq_true_eq] using hv) i

theorem resident_success (haccepted : cfg.accepted color tr) (v : V) (hv : v ∈ cfg.blue color)
    (j : WireToken cfg) :
    j ∈ (walked cfg color bits encode births choices v).sample.walk.resident ↔
      ∃ i : Successful cfg color tr, redId cfg color i.val = j ∧
        (ackData cfg color tr hp i).finish.val = v := by
  rw [blue_resident cfg color bits encode births choices hbirths hchoices haccepted v hv j]
  constructor
  · intro hfinal
    have himage : ∃ i, redId cfg color i = j := by
      by_contra hn
      rw [history_off cfg color bits encode births choices j hn (Fin.last (8*cfg.H))] at hfinal
      cases hfinal
    obtain ⟨i,rfl⟩ := himage
    have hs := (final_blue_iff cfg color bits encode births choices i ⟨v,hv⟩).mpr hfinal
    let success : Successful cfg color tr := ⟨i,by rw [hs]; rfl⟩
    refine ⟨success,rfl,?_⟩
    have he := success_final_state cfg color tr hp success
    change tr i (Fin.last (8*cfg.H)) = _ at he
    rw [hs] at he
    exact (congrArg Subtype.val (Option.some.inj (Sum.inr.inj he))).symm
  · rintro ⟨i,rfl,hfinish⟩
    have h := (final_blue_iff cfg color bits encode births choices i.val
      (ackData cfg color tr hp i).finish).mp (success_final_state cfg color tr hp i)
    simpa only [hfinish] using h

def successId (trace₀ : cfg.Trace color) (i : Successful cfg color trace₀) : WireToken cfg := redId cfg color i.val

theorem successId_injective (trace₀ : cfg.Trace color) : Function.Injective (successId cfg color trace₀) :=
  (redId_injective cfg color).comp Subtype.val_injective

def canonicalAckStart (trace₀ : cfg.Trace color) (hpos : 0 < cfg.law.weight ⟨color,trace₀⟩) :
    Successful cfg color trace₀ → Option V :=
  RouteExecution.start (ackActive cfg color trace₀) (fun i => (ackData cfg color trace₀ hpos i).walk.getVert)

theorem ackStart_accepted (trace₀ : cfg.Trace color) (hpos : 0 < cfg.law.weight ⟨color,trace₀⟩)
    (ha : cfg.accepted color trace₀) (i : Successful cfg color trace₀) :
    canonicalAckStart cfg color trace₀ hpos i = some (ackData cfg color trace₀ hpos i).finish.val := by
  simp [canonicalAckStart,RouteExecution.start,ackActive,ha]

theorem ackStart_rejected (trace₀ : cfg.Trace color) (hpos : 0 < cfg.law.weight ⟨color,trace₀⟩)
    (ha : ¬cfg.accepted color trace₀) (i : Successful cfg color trace₀) :
    canonicalAckStart cfg color trace₀ hpos i = none := by
  simp [canonicalAckStart,RouteExecution.start,ackActive,ha]

theorem extendedAckStart_accepted (trace₀ : cfg.Trace color) (hpos : 0 < cfg.law.weight ⟨color,trace₀⟩)
    (ha : cfg.accepted color trace₀) (j : WireToken cfg) (v : V) :
    TokenExtension.extendStart (successId cfg color trace₀) (canonicalAckStart cfg color trace₀ hpos) j = some v ↔
      ∃ i : Successful cfg color trace₀, redId cfg color i.val = j ∧
        (ackData cfg color trace₀ hpos i).finish.val = v := by
  by_cases hj : ∃ i, successId cfg color trace₀ i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [TokenExtension.start_embed _ (successId_injective cfg color trace₀),ackStart_accepted cfg color trace₀ hpos ha]
    simp only [Option.some.injEq]
    constructor
    · intro hv
      exact ⟨i,rfl,hv⟩
    · rintro ⟨i',heq,hv⟩
      have hi' : i' = i := successId_injective cfg color trace₀ heq
      exact hi' ▸ hv
  · rw [TokenExtension.start_outside _ _ j hj]
    constructor
    · intro hh; cases hh
    · rintro ⟨i,hi,_⟩
      exact False.elim (hj ⟨i,hi⟩)

theorem extendedAckStart_rejected (trace₀ : cfg.Trace color) (hpos : 0 < cfg.law.weight ⟨color,trace₀⟩)
    (ha : ¬cfg.accepted color trace₀) (j : WireToken cfg) :
    TokenExtension.extendStart (successId cfg color trace₀) (canonicalAckStart cfg color trace₀ hpos) j = none := by
  by_cases hj : ∃ i, successId cfg color trace₀ i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [TokenExtension.start_embed _ (successId_injective cfg color trace₀),ackStart_rejected cfg color trace₀ hpos ha]
  · exact TokenExtension.start_outside _ _ j hj

/-- Exact ACK initialization, both on accepted phases and on rejections.
All successful blue residents are included, and no other token is included. -/
theorem ack_initial_residents (v : V) :
    (if decide (cfg.accepted color tr) && decide (v ∈ cfg.blue color) then
      (walked cfg color bits encode births choices v).sample.walk.resident else ∅) =
      univ.filter (fun i => TokenExtension.extendStart (successId cfg color tr)
        (canonicalAckStart cfg color tr hp) i = some v) := by
  by_cases ha : cfg.accepted color tr
  · ext j
    rw [mem_filter]
    simp only [mem_univ,true_and,extendedAckStart_accepted cfg color tr hp ha]
    by_cases hv : v ∈ cfg.blue color
    · simpa only [ha,hv,decide_true,Bool.true_and,if_true] using
        resident_success cfg color bits encode births choices hbirths hchoices ha v hv j
    · simp only [ha,hv,decide_true,decide_false,Bool.true_and,Bool.false_eq_true,if_false,notMem_empty,false_iff]
      rintro ⟨i,_,hi⟩
      exact hv (hi ▸ (ackData cfg color tr hp i).finish.property)
  · ext j
    simp [ha,extendedAckStart_rejected cfg color tr hp ha]

/-- The same contract applies to the actual node state after a correct
OR-check, since that check changes only its accepted bit. -/
theorem checked_ack_initial (node : Global cfg.graph (NodePhase.State V cfg.r))
    (hsample : ∀ v, (node v).sample = (walked cfg color bits encode births choices v).sample)
    (hblue : ∀ v, (node v).colors.blue = decide (v ∈ cfg.blue color))
    (haccepted : ∀ v, (node v).accepted = decide (cfg.accepted color tr)) (v : V) :
    (if (node v).accepted && (node v).colors.blue then (node v).sample.walk.resident else ∅) =
      univ.filter (fun i => TokenExtension.extendStart (successId cfg color tr)
        (canonicalAckStart cfg color tr hp) i = some v) := by
  rw [hsample,hblue,haccepted]
  exact ack_initial_residents cfg color bits encode births choices hbirths hchoices v

theorem actual_check_sample
    (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))
    (checkChoices : (NodePhase.check (r := cfg.r) cfg.cap treeOr).Choices) (v : V) :
    ((NodePhase.check cfg.cap treeOr).eval cfg.graph
      (walked cfg color bits encode births choices) checkChoices v).sample =
      (walked cfg color bits encode births choices v).sample := by
  simp only [NodePhase.check,eval_focus]

theorem actual_check_blue
    (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))
    (checkChoices : (NodePhase.check (r := cfg.r) cfg.cap treeOr).Choices) (v : V) :
    ((NodePhase.check cfg.cap treeOr).eval cfg.graph
      (walked cfg color bits encode births choices) checkChoices v).colors.blue =
      decide (v ∈ cfg.blue color) := by
  simp only [NodePhase.check,eval_focus]
  rfl

theorem bool_false_or {J : Type*} (out : Bool) (input : J → Bool)
    (h : out = true ↔ ∃ j, input j = true) : out = false ↔ ∀ j, input j = false := by
  constructor
  · intro ho j
    cases hj : input j
    · rfl
    · have he := h.mpr ⟨j,hj⟩
      rw [ho] at he
      cases he
  · intro hi
    cases ho : out
    · rfl
    · obtain ⟨j,hj⟩ := h.mp ho
      rw [hi j] at hj
      cases hj

include hbirths hchoices in
/-- A correct actual OR-program writes exactly the analyzed phase decision
at every node. Its only graph communication is the supplied OR-program. -/
theorem actual_check_accepted
    (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))
    (hOr : ∀ (input : Global cfg.graph (NodePhase.CheckFrame V)) (coins : treeOr.Choices) v,
      (treeOr.eval cfg.graph input coins v).down = true ↔ ∃ u, (input u).down = true)
    (checkChoices : (NodePhase.check (r := cfg.r) cfg.cap treeOr).Choices) (v : V) :
    ((NodePhase.check cfg.cap treeOr).eval cfg.graph
      (walked cfg color bits encode births choices) checkChoices v).accepted =
      decide (cfg.accepted color tr) := by
  apply Bool.eq_iff_iff.mpr
  simp only [NodePhase.check,eval_focus,Bool.not_eq_true_eq_eq_false,decide_eq_true_eq]
  rw [bool_false_or _ _ (hOr _ _ v)]
  exact local_acceptance cfg color bits encode births choices hbirths hchoices

/-- The two exact input facts consumed by the proved ACK loop hold for the
real node state produced by sampling followed by the real global check. -/
theorem checked_ack_contract
    (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))
    (hOr : ∀ (input : Global cfg.graph (NodePhase.CheckFrame V)) (coins : treeOr.Choices) v,
      (treeOr.eval cfg.graph input coins v).down = true ↔ ∃ u, (input u).down = true)
    (checkChoices : (NodePhase.check (r := cfg.r) cfg.cap treeOr).Choices) :
    let node := (NodePhase.check cfg.cap treeOr).eval cfg.graph
      (walked cfg color bits encode births choices) checkChoices
    (∀ v, (if (node v).accepted && (node v).colors.blue then (node v).sample.walk.resident else ∅) =
      univ.filter (fun i => TokenExtension.extendStart (successId cfg color tr)
        (canonicalAckStart cfg color tr hp) i = some v)) ∧
    (cfg.accepted color tr → ∀ v (i : Successful cfg color tr),
      (node v).sample.walk.previous (successId cfg color tr i) =
        (execution cfg color tr (8*cfg.H)).previous v i.val) := by
  dsimp only
  constructor
  · intro v
    exact checked_ack_initial cfg color bits encode births choices hbirths hchoices _
      (actual_check_sample cfg color bits encode births choices treeOr checkChoices)
      (actual_check_blue cfg color bits encode births choices treeOr checkChoices)
      (actual_check_accepted cfg color bits encode births choices hbirths hchoices treeOr hOr checkChoices) v
  · intro ha v i
    rw [actual_check_sample]
    exact sample_previous cfg color bits encode births choices hbirths hchoices ha v i.val

end
end Congest.NodePhaseSample
