import Congest.MarkovRestriction
import Congest.NodePhaseFlow
import Congest.LocalTokenBlue
import Congest.TokenExtension

/-!
# Actual phase sampling and its canonical labelled trace

This connects the concrete local creation and random-walk programs to the
phase kernel: unused wire-token IDs stay absent, the remaining physical
history has the exact labelled trace law, the actual local check accepts
precisely the analyzed event, and accepted immutable pointers agree.
-/

set_option maxHeartbeats 800000

namespace Congest.NodePhaseSample

open NetworkProgram NetworkProgram.Program Sampling Sampling.Flow.Exits
open PhaseKernel PhaseExecution Finset LocalTokenRefinement NodePhaseFlow
noncomputable section

universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining) (color : Remaining → Bool)
variable [LinearOrder (Delivery.Token cfg color)]

local instance graphAdj : DecidableRel cfg.graph.Adj := fun _ _ => Classical.propDecidable _
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _
local instance redMembership (c : Remaining → Bool) : DecidablePred (fun v : V => v ∈ cfg.red c) :=
  fun _ => Classical.propDecidable _

abbrev WireToken := NodePhase.Token V cfg.r

def redId (i : Delivery.Token cfg color) : WireToken cfg :=
  NodePhase.token (cfg.embed i.1.val) i.2

theorem redId_injective : Function.Injective (redId cfg color) := by
  intro i j h
  have hp := congrArg ofLex h
  change (cfg.embed i.1.val,i.2) = (cfg.embed j.1.val,j.2) at hp
  apply Prod.ext
  · exact Subtype.ext (cfg.embed_injective (congrArg Prod.fst hp))
  · exact congrArg (fun p : V × Fin cfg.r => p.2) hp

abbrev Births := (NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).Choices

def input : Global cfg.graph (fun view => NodePhase.Colors V × NodeFlow.State V (Fintype.card V) view) :=
  fun v => (colors cfg color v,flow cfg color v)

def created (births : Births cfg) : Global cfg.graph (NodePhase.State V cfg.r) :=
  (NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).eval cfg.graph (input cfg color) births

def initial (births : Births cfg) (i : WireToken cfg) : Option V :=
  if NodePhase.origin i ∈ cfg.red color then
    if (births (NodePhase.origin i) (NodePhase.trial i)).down then some (NodePhase.origin i) else none
  else none

def smallInitial (births : Births cfg) (i : Delivery.Token cfg color) : Option V :=
  if (births (cfg.embed i.1.val) i.2).down then some (cfg.embed i.1.val) else none

theorem origin_red (i : Delivery.Token cfg color) : cfg.embed i.1.val ∈ cfg.red color :=
  ⟨i.1.val,rfl,i.1.property⟩

theorem initial_on (births : Births cfg) (i : Delivery.Token cfg color) :
    initial cfg color births (redId cfg color i) = smallInitial cfg color births i := by
  simp only [initial,redId,NodePhase.origin,NodePhase.trial,NodePhase.token,ofLex_toLex,
    if_pos (origin_red cfg color i),smallInitial]

theorem redId_image (i : WireToken cfg) :
    (∃ j, redId cfg color j = i) ↔ NodePhase.origin i ∈ cfg.red color := by
  constructor
  · rintro ⟨j,rfl⟩
    exact origin_red cfg color j
  · rintro ⟨o,ho,hc⟩
    refine ⟨(⟨o,hc⟩,NodePhase.trial i),?_⟩
    change toLex (cfg.embed o,NodePhase.trial i) = i
    rw [ho]
    exact toLex_ofLex i

theorem initial_off (births : Births cfg) (i : WireToken cfg)
    (hi : ¬ ∃ j, redId cfg color j = i) : initial cfg color births i = none := by
  simp [initial,not_imp_not.mpr (redId_image cfg color i).mpr hi]

theorem initial_extension (births : Births cfg) :
    TokenExtension.extendStart (redId cfg color) (smallInitial cfg color births) = initial cfg color births :=
  TokenExtension.extendStart_eq (redId cfg color) (redId_injective cfg color)
    (smallInitial cfg color births) (initial cfg color births)
    (initial_on cfg color births) (initial_off cfg color births)

theorem initial_some_iff (births : Births cfg) (i : WireToken cfg) (v : V) :
    initial cfg color births i = some v ↔
      NodePhase.origin i = v ∧ v ∈ cfg.red color ∧ (births v (NodePhase.trial i)).down = true := by
  by_cases hr : NodePhase.origin i ∈ cfg.red color
  · cases hc : (births (NodePhase.origin i) (NodePhase.trial i)).down <;>
      simp [initial,hr,hc] <;> aesop
  · constructor
    · intro h
      simp [initial,hr] at h
    · rintro ⟨heq,hred,_⟩
      exact False.elim (hr (heq.symm ▸ hred))

theorem created_resident (births : Births cfg) (v : V) :
    (created cfg color births v).sample.walk.resident =
      univ.filter (fun i => initial cfg color births i = some v) := by
  ext i
  have hi : NodePhase.token (NodePhase.origin i) (NodePhase.trial i) = i := toLex_ofLex i
  rw [← hi]
  rw [show (created cfg color births v).sample.walk.resident =
    (((NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).eval cfg.graph
      (input cfg color) births v).sample.walk.resident) by rfl]
  rw [NodePhaseProbability.creation_resident]
  simp only [mem_filter,mem_univ,true_and,initial_some_iff,input,colors,
    NodePhaseProbability.colorsFrom,decide_eq_true_eq,NodePhase.origin,NodePhase.trial,
    NodePhase.token,ofLex_toLex]
  tauto

theorem created_core (births : Births cfg) :
    Core (WalkExecution.initial (initial cfg color births)) 0
      (fun v => (created cfg color births v).sample.walk) := by
  constructor
  · intro v
    simpa only [WalkExecution.initial] using created_resident cfg color births v
  · intro v
    exact created_resident cfg color births v
  · intro v; rfl
  · intro v w; rfl
  · intro v; rfl
  · intro v; rfl
  · intro v
    funext i
    have hr := created_resident cfg color births v
    simp only [created,NodePhase.creationProgram,eval,NodePhase.creationDraw,NodePhase.emptyWalk] at hr ⊢
    rw [hr]
    simp [WalkExecution.initial]

theorem created_stopped (births : Births cfg) (v : V) :
    (created cfg color births v).sample.stopped = ∅ := rfl

theorem created_blue (births : Births cfg) (v : V) :
    (created cfg color births v).sample.blue = StateTransport.blueBool (cfg.blue color) v := rfl

theorem created_policy (births : Births cfg) (v : V) :
    (created cfg color births v).sample.policy = (flow cfg color v).idLaw (view cfg.graph v) := rfl

def birthLaw : Distribution (Births cfg) :=
  (NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r).law cfg.graph (input cfg color)

theorem smallInitial_law : (birthLaw cfg color).map (smallInitial cfg color) =
    Distribution.independent (fun i => (cfg.initial color i).map (NodeFlow.physicalState (cfg.blue color))) := by
  have hemb : Function.Injective (fun o : Config.RedOrigin color => cfg.embed o.val) :=
    cfg.embed_injective.comp Subtype.val_injective
  have h := NodePhaseProbability.creation_position_law cfg.graph (Fintype.card V) cfg.r
    (input cfg color) (fun o : Config.RedOrigin color => cfg.embed o.val) hemb
  change (birthLaw cfg color).map (smallInitial cfg color) = _ at h
  rw [h]
  congr 1
  funext i
  exact creation_initial cfg color i

theorem smallInitial_positive (births : Births cfg) (hbirths : 0 < (birthLaw cfg color).weight births) :
    0 < (Distribution.independent
      (fun i => (cfg.initial color i).map (NodeFlow.physicalState (cfg.blue color)))).weight
      (smallInitial cfg color births) := by
  rw [← smallInitial_law]
  exact LocalTokenSupport.Distribution.positive_map_atom _ _ births hbirths

variable (bits : ℕ) (encode : WireToken cfg ↪ Fin (2^bits))

abbrev WalkChoices := (LocalTokenRandom.run (Id := V) cfg.cap bits (8*cfg.H) encode).Choices

def walkLaw (births : Births cfg) : Distribution (WalkChoices cfg bits encode) :=
  (LocalTokenRandom.run cfg.cap bits (8*cfg.H) encode).law cfg.graph
    (fun v => (created cfg color births v).sample)

def walked (births : Births cfg) (choices : WalkChoices cfg bits encode) :
    Global cfg.graph (NodePhase.State V cfg.r) := fun v =>
  { (created cfg color births v) with
    sample := ((LocalTokenRandom.run cfg.cap bits (8*cfg.H) encode).eval cfg.graph
      (fun u => (created cfg color births u).sample) choices v) }

def history (births : Births cfg) (choices : WalkChoices cfg bits encode) :
    Fin (8*cfg.H+1) → WireToken cfg → Option V :=
  LocalTokenRandom.ghost (StateTransport.blueBool (cfg.blue color)) (initial cfg color births)
    cfg.cap bits encode (8*cfg.H) choices

def redHistory (births : Births cfg) (choices : WalkChoices cfg bits encode) :
    Fin (8*cfg.H+1) → Delivery.Token cfg color → Option V :=
  MarkovRestriction.restrictHistory (redId cfg color) (8*cfg.H) (history cfg color bits encode births choices)

def trace (births : Births cfg) (choices : WalkChoices cfg bits encode) : cfg.Trace color :=
  StateTransport.labelHistory (cfg.blue color) (8*cfg.H) (redHistory cfg color bits encode births choices)

theorem redHistory_positive (births : Births cfg) (choices : WalkChoices cfg bits encode)
    (hchoices : 0 < (walkLaw cfg color bits encode births).weight choices) :
    0 < ((Distribution.pure (smallInitial cfg color births)).trajectories
      (IndependentTrajectories.jointKernel (fun (_ : Delivery.Token cfg color) =>
        LocalTokenRandom.kernel (StateTransport.blueBool (cfg.blue color))
          (fun v => (flow cfg color v).idLaw (view cfg.graph v)))) (8*cfg.H)).weight
      (redHistory cfg color bits encode births choices) := by
  have hh := LocalTokenSupport.ghost_positive cfg.graph (initial cfg color births)
    cfg.cap bits (8*cfg.H) encode (fun v => (created cfg color births v).sample) choices hchoices
  change 0 < ((Distribution.pure (initial cfg color births)).trajectories
    (IndependentTrajectories.jointKernel (fun (_ : WireToken cfg) =>
      LocalTokenRandom.kernel (StateTransport.blueBool (cfg.blue color))
        (fun v => (flow cfg color v).idLaw (view cfg.graph v)))) (8*cfg.H)).weight
    (history cfg color bits encode births choices) at hh
  have hm := LocalTokenSupport.Distribution.positive_map_atom _
    (MarkovRestriction.restrictHistory (redId cfg color) (8*cfg.H)) _ hh
  rw [MarkovRestriction.pure_trajectories_restrict (redId cfg color) (redId_injective cfg color)] at hm
  have hi : MarkovRestriction.restrict (redId cfg color) (initial cfg color births) =
      smallInitial cfg color births := funext (initial_on cfg color births)
  rw [hi] at hm
  exact hm

theorem trace_positive (births : Births cfg) (choices : WalkChoices cfg bits encode)
    (hbirths : 0 < (birthLaw cfg color).weight births)
    (hchoices : 0 < (walkLaw cfg color bits encode births).weight choices) :
    0 < (cfg.tokenLaw color).weight (trace cfg color bits encode births choices) := by
  have hm := MarkovRestriction.positive_mixture
    (Distribution.independent (fun i => (cfg.initial color i).map (NodeFlow.physicalState (cfg.blue color))))
    (IndependentTrajectories.jointKernel (fun (_ : Delivery.Token cfg color) =>
      LocalTokenRandom.kernel (StateTransport.blueBool (cfg.blue color))
        (fun v => (flow cfg color v).idLaw (view cfg.graph v)))) (8*cfg.H)
    (smallInitial cfg color births) (redHistory cfg color bits encode births choices)
    (smallInitial_positive cfg color births hbirths)
    (redHistory_positive cfg color bits encode births choices hchoices)
  exact StateTransport.labelled_history_positive (cfg.blue color) (cfg.exits color)
    (fun v => (flow cfg color v).idLaw (view cfg.graph v)) (policy cfg color)
    (cfg.initial color) (8*cfg.H) (redHistory cfg color bits encode births choices) hm

theorem phase_positive (births : Births cfg) (choices : WalkChoices cfg bits encode)
    (hbirths : 0 < (birthLaw cfg color).weight births)
    (hchoices : 0 < (walkLaw cfg color bits encode births).weight choices) :
    0 < cfg.law.weight ⟨color,trace cfg color bits encode births choices⟩ := by
  apply mul_pos _ (trace_positive cfg color bits encode births choices hbirths hchoices)
  change 0 < ∏ o : Remaining, (Distribution.bernoulli (1/2) (by norm_num) (by norm_num)).weight (color o)
  apply Finset.prod_pos
  intro o _
  cases color o <;> norm_num [Distribution.bernoulli]

theorem redHistory_law (births : Births cfg) :
    (walkLaw cfg color bits encode births).map (redHistory cfg color bits encode births) =
      (Distribution.pure (smallInitial cfg color births)).trajectories
        (IndependentTrajectories.jointKernel (fun (_ : Delivery.Token cfg color) =>
          LocalTokenRandom.kernel (StateTransport.blueBool (cfg.blue color))
            (fun v => (flow cfg color v).idLaw (view cfg.graph v)))) (8*cfg.H) := by
  have hh := LocalTokenRandom.ghost_law cfg.graph cfg.cap bits (8*cfg.H) encode
    (fun v => (created cfg color births v).sample) (initial cfg color births)
  change (walkLaw cfg color bits encode births).map (history cfg color bits encode births) = _ at hh
  unfold redHistory
  rw [← LocalRandomness.map_map _ (history cfg color bits encode births)
    (MarkovRestriction.restrictHistory (redId cfg color) (8*cfg.H)),hh]
  rw [MarkovRestriction.pure_trajectories_restrict (redId cfg color) (redId_injective cfg color)]
  have hi : MarkovRestriction.restrict (redId cfg color) (initial cfg color births) =
      smallInitial cfg color births := funext (initial_on cfg color births)
  rw [hi]
  rfl

abbrev PrefixChoices := Σ _births : Births cfg, WalkChoices cfg bits encode

def prefixLaw : Distribution (PrefixChoices cfg bits encode) :=
  (birthLaw cfg color).sigma (walkLaw cfg color bits encode)

/-- Exact law of the extracted canonical red-token trace over the real
creation coins and real local random-walk choices, with all unused coins
integrated out. This is the probabilistic semantic bridge for one color. -/
theorem prefix_trace_law :
    (prefixLaw cfg color bits encode).map
      (fun choice => trace cfg color bits encode choice.1 choice.2) = cfg.tokenLaw color := by
  apply LocalRandomness.distribution_eq_of_expect
  intro f
  rw [Distribution.expect_map]
  change ((birthLaw cfg color).sigma (walkLaw cfg color bits encode)).expect
    (fun choice => f (trace cfg color bits encode choice.1 choice.2)) = _
  rw [Distribution.expect_sigma]
  let physicalInitial := Distribution.independent
    (fun i => (cfg.initial color i).map (NodeFlow.physicalState (cfg.blue color)))
  let K := IndependentTrajectories.jointKernel (fun (_ : Delivery.Token cfg color) =>
    LocalTokenRandom.kernel (StateTransport.blueBool (cfg.blue color))
      (fun v => (flow cfg color v).idLaw (view cfg.graph v)))
  let observable := fun h => f (StateTransport.labelHistory (cfg.blue color) (8*cfg.H) h)
  have inner (births : Births cfg) :
      (walkLaw cfg color bits encode births).expect
        (fun choices => f (trace cfg color bits encode births choices)) =
      ((Distribution.pure (smallInitial cfg color births)).trajectories K (8*cfg.H)).expect observable := by
    rw [← redHistory_law]
    rw [Distribution.expect_map]
    rfl
  simp_rw [inner]
  rw [← Distribution.expect_map (birthLaw cfg color) (smallInitial cfg color)
    (fun initial => ((Distribution.pure initial).trajectories K (8*cfg.H)).expect observable),
    smallInitial_law,MarkovRestriction.mixture_expect]
  have hh := StateTransport.labelled_history_law (cfg.blue color) (cfg.exits color)
    (fun v => (flow cfg color v).idLaw (view cfg.graph v)) (policy cfg color) (cfg.initial color) (8*cfg.H)
  have he := Distribution.expect_map (physicalInitial.trajectories K (8*cfg.H))
    (StateTransport.labelHistory (cfg.blue color) (8*cfg.H)) f
  rw [hh] at he
  exact he.symm

/-- Absence is absorbing even for unused ghost coordinates. -/
theorem ghost_none {J : Type u} [Fintype J] [LinearOrder J]
    (blue : V → Bool) (start : J → Option V) (B b T : ℕ) (enc : J ↪ Fin (2^b))
    (choices : (LocalTokenRandom.run (Id := V) B b T enc).Choices) (i : J) (hi : start i = none) :
    ∀ t, LocalTokenRandom.ghost blue start B b enc T choices t i = none := by
  induction T with
  | zero => intro t; exact hi
  | succ T ih =>
      intro t
      refine Fin.lastCases ?_ (fun j => ?_) t
      · simp only [LocalTokenRandom.ghost,Fin.snoc_last]
        exact LocalTokenRefinement.next_none blue _ _ i (ih choices.1 (Fin.last T))
      · simpa only [LocalTokenRandom.ghost,Fin.snoc_castSucc] using ih choices.1 j

theorem ghost_zero {J : Type u} [Fintype J] [LinearOrder J]
    (blue : V → Bool) (start : J → Option V) (B b T : ℕ) (enc : J ↪ Fin (2^b))
    (choices : (LocalTokenRandom.run (Id := V) B b T enc).Choices) :
    LocalTokenRandom.ghost blue start B b enc T choices 0 = start := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change Fin.snoc (α := fun _ => J → Option V)
        (LocalTokenRandom.ghost blue start B b enc T choices.1) _ (Fin.castSucc (0 : Fin (T+1))) = _
      rw [Fin.snoc_castSucc]
      exact ih choices.1

theorem history_off (births : Births cfg) (choices : WalkChoices cfg bits encode)
    (i : WireToken cfg) (hi : ¬ ∃ j, redId cfg color j = i) (t : Fin (8*cfg.H+1)) :
    history cfg color bits encode births choices t i = none :=
  ghost_none (StateTransport.blueBool (cfg.blue color)) (initial cfg color births)
    cfg.cap bits (8*cfg.H) encode choices i (initial_off cfg color births i hi) t

theorem trace_start (births : Births cfg) (choices : WalkChoices cfg bits encode) :
    TraceExecution.start Subtype.val Subtype.val (trace cfg color bits encode births choices) =
      smallInitial cfg color births := by
  rw [trace,StateTransport.labelHistory_start]
  change (fun i => history cfg color bits encode births choices 0 (redId cfg color i)) = _
  rw [show history cfg color bits encode births choices 0 = initial cfg color births from
    ghost_zero (StateTransport.blueBool (cfg.blue color)) (initial cfg color births)
      cfg.cap bits (8*cfg.H) encode choices]
  exact funext (initial_on cfg color births)

theorem trace_tape_extension (births : Births cfg) (choices : WalkChoices cfg bits encode) :
    TokenExtension.extendTape (redId cfg color)
      (TraceExecution.tape Subtype.val Subtype.val (trace cfg color bits encode births choices)) =
      LocalTokenSupport.historyTape (StateTransport.blueBool (cfg.blue color)) (8*cfg.H)
        (history cfg color bits encode births choices) := by
  apply TokenExtension.extendTape_eq (redId cfg color) (redId_injective cfg color)
  · intro t i
    rw [trace,StateTransport.labelHistory_tape]
    simp only [LocalTokenSupport.historyTape]
    split_ifs <;> rfl
  · intro t i hi
    by_cases ht : t < 8*cfg.H
    · simp only [LocalTokenSupport.historyTape,if_pos ht,LocalTokenSupport.movement]
      change (match history cfg color bits encode births choices _ i with
        | none => none
        | some v => _) = none
      rw [history_off cfg color bits encode births choices i hi]
    · simp [LocalTokenSupport.historyTape,ht]

/-- The implementable local reject bits accept exactly the event used in
the phase probability kernel. -/
theorem local_acceptance (births : Births cfg) (choices : WalkChoices cfg bits encode)
    (hbirths : 0 < (birthLaw cfg color).weight births)
    (hchoices : 0 < (walkLaw cfg color bits encode births).weight choices) :
    (∀ v, (NodePhase.localReject cfg.cap (view cfg.graph v)
      (walked cfg color bits encode births choices v)).down = false) ↔
      cfg.accepted color (trace cfg color bits encode births choices) := by
  have ha := LocalTokenSupport.acceptance_of_positive cfg.graph (initial cfg color births)
    cfg.cap bits (8*cfg.H) encode (fun v => (created cfg color births v).sample)
    (created_core cfg color births) (created_stopped cfg color births)
    (policy_support cfg color) choices hchoices
  change LocalTokenRun.Accepted cfg.graph cfg.cap
    (fun v => (walked cfg color bits encode births choices v).sample) ↔
    WalkExecution.Good cfg.cap
      (LocalTokenSupport.historyTape (StateTransport.blueBool (cfg.blue color)) (8*cfg.H)
        (history cfg color bits encode births choices)) (8*cfg.H) at ha
  rw [← trace_tape_extension,TokenExtension.good_iff (redId cfg color) (redId_injective cfg color)] at ha
  have hp := PhaseExecution.acceptance cfg color (trace cfg color bits encode births choices)
    (phase_positive cfg color bits encode births choices hbirths hchoices)
  rw [WalkExecution.accepted_iff_good] at hp
  exact ha.trans hp

/-- Every immutable walk predecessor in an accepted real execution is the
predecessor used by the canonical phase path extraction. -/
theorem sample_previous (births : Births cfg) (choices : WalkChoices cfg bits encode)
    (hbirths : 0 < (birthLaw cfg color).weight births)
    (hchoices : 0 < (walkLaw cfg color bits encode births).weight choices)
    (haccepted : cfg.accepted color (trace cfg color bits encode births choices))
    (v : V) (i : Delivery.Token cfg color) :
    (walked cfg color bits encode births choices v).sample.walk.previous (redId cfg color i) =
      (execution cfg color (trace cfg color bits encode births choices) (8*cfg.H)).previous v i := by
  have ha : LocalTokenRun.Accepted cfg.graph cfg.cap
      (fun v => (walked cfg color bits encode births choices v).sample) :=
    (local_acceptance cfg color bits encode births choices hbirths hchoices).mpr haccepted
  have hc := LocalTokenSupport.accepted_core_of_positive cfg.graph (initial cfg color births)
    cfg.cap bits (8*cfg.H) encode (fun v => (created cfg color births v).sample)
    (created_core cfg color births) (created_stopped cfg color births)
    (policy_support cfg color) choices hchoices ha
  change Core (WalkExecution.capped cfg.cap
    (LocalTokenSupport.historyTape (StateTransport.blueBool (cfg.blue color)) (8*cfg.H)
      (history cfg color bits encode births choices)) (initial cfg color births) (8*cfg.H)) (8*cfg.H)
    (fun v => (walked cfg color bits encode births choices v).sample.walk) at hc
  rw [← trace_tape_extension,← initial_extension,← trace_start cfg color bits encode births choices] at hc
  rw [congrFun (hc.previous v) (redId cfg color i)]
  have hp := (PhaseExecution.acceptance cfg color (trace cfg color bits encode births choices)
    (phase_positive cfg color bits encode births choices hbirths hchoices)).mpr haccepted
  have hg := (WalkExecution.accepted_iff_good cfg.cap _ _ (8*cfg.H)).mp hp
  exact TokenExtension.capped_previous_embed (redId cfg color) (redId_injective cfg color)
    cfg.cap _ _ (8*cfg.H) hg (8*cfg.H) le_rfl v i

end
end Congest.NodePhaseSample
