import Congest.NodePhaseLaw

/-! The full real phase-choice distribution pushes forward to the paper's
finite phase kernel, including the actual color, creation and movement draws. -/

namespace Congest.NodePhaseLaw

open NetworkProgram NetworkProgram.Program Sampling PhaseKernel
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {V Remaining : Type u} [Fintype V] [LinearOrder V]
  [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : Config V Remaining)
attribute [local instance] graphAdj blueMembership
variable (bits tagBits : ℕ) (encode : NodePhase.Token V cfg.r ↪ Fin (2^bits))
variable (tagEncode : (NodePhase.Token V cfg.r × NodePhase.Tag cfg.r) ↪ Fin (2^tagBits))
variable (treeOr : Program V (NodePhase.CheckFrame V) (NodePhase.CheckFrame V))
local instance rawWalkFintype : Fintype (NodePhaseSample.WalkChoices cfg bits encode) :=
  Program.choicesFintype (LocalTokenRandom.run (Id := V) cfg.cap bits (8*cfg.H) encode)

def tailCode : Program V (NodePhase.State V cfg.r) (NodePhase.State V cfg.r) :=
  (NodePhase.check cfg.cap treeOr).seq
    ((NodePhase.acknowledgements cfg.r cfg.cap bits (8*cfg.H) encode).seq
      (NodePhase.finalization cfg.r cfg.cap tagBits (8*cfg.H) tagEncode))

def birthSuffix : Program V
    (fun view => NodePhase.Colors V × NodeFlow.State V (Fintype.card V) view) (NodePhase.State V cfg.r) :=
  (NodePhase.creationProgram (Fintype.card V) cfg.r).seq
    ((NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode).seq
      (tailCode cfg bits tagBits encode tagEncode treeOr))

def flowSuffix : Program V (NodePhase.Colored V) (NodePhase.State V cfg.r) :=
  (NodePhaseFlow.flowCode cfg).seq (birthSuffix cfg bits tagBits encode tagEncode treeOr)

def sampleExtract (choice : (NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode).Choices) :
    NodePhaseSample.WalkChoices cfg bits encode :=
  unframeChoices (NodePhase.State V cfg.r) (LocalTokenRandom.run cfg.cap bits (8*cfg.H) encode) choice.2.1

def birthTrace (c : Remaining → Bool) (choice : (birthSuffix cfg bits tagBits encode tagEncode treeOr).Choices) :
    cfg.Trace c :=
  NodePhaseSample.trace cfg c bits encode choice.1 (sampleExtract cfg bits encode choice.2.1)

theorem sampling_choice_law (c : Remaining → Bool) (birth : NodePhaseSample.Births cfg) :
    ((NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode).law cfg.graph
      (NodePhaseSample.created cfg c birth)).map (sampleExtract cfg bits encode) =
      NodePhaseSample.walkLaw cfg c bits encode birth :=
  focus_choice_law cfg.graph
    (fun (view : View V) (memory : NodePhase.State V cfg.r view) => memory.sample)
    (fun (view : View V) (memory : NodePhase.State V cfg.r view) sample => { memory with sample := sample })
    (LocalTokenRandom.run cfg.cap bits (8*cfg.H) encode) (NodePhaseSample.created cfg c birth)

theorem birthSuffix_expect (c : Remaining → Bool) (f : cfg.Trace c → ℝ) :
    ((birthSuffix cfg bits tagBits encode tagEncode treeOr).law cfg.graph (NodePhaseSample.input cfg c)).expect
      (fun choice => f (birthTrace cfg bits tagBits encode tagEncode treeOr c choice)) =
      (cfg.tokenLaw c).expect f := by
  letI := tokenOrder cfg c
  let create := NodePhase.creationProgram (Id := V) (Fintype.card V) cfg.r
  let sample := NodePhase.sampling cfg.r cfg.cap bits (8*cfg.H) encode
  let tail := tailCode cfg bits tagBits encode tagEncode treeOr
  have inner (birth : NodePhaseSample.Births cfg) :
      ((sample.seq tail).law cfg.graph (NodePhaseSample.created cfg c birth)).expect
        (fun choice => f (NodePhaseSample.trace cfg c bits encode birth (sampleExtract cfg bits encode choice.1))) =
      (NodePhaseSample.walkLaw cfg c bits encode birth).expect
        (fun choice => f (NodePhaseSample.trace cfg c bits encode birth choice)) := by
    have hi := choice_ignore_seq_right cfg.graph sample tail (NodePhaseSample.created cfg c birth)
      (fun choice => f (NodePhaseSample.trace cfg c bits encode birth (sampleExtract cfg bits encode choice)))
    have hm := Distribution.expect_map (sample.law cfg.graph (NodePhaseSample.created cfg c birth))
      (sampleExtract cfg bits encode) (fun choice => f (NodePhaseSample.trace cfg c bits encode birth choice))
    rw [sampling_choice_law cfg bits encode c birth] at hm
    exact hi.trans hm.symm
  have hs := choice_expect_seq cfg.graph create (sample.seq tail) (NodePhaseSample.input cfg c)
    (fun birth choice => f (NodePhaseSample.trace cfg c bits encode birth (sampleExtract cfg bits encode choice.1)))
  change _ = (NodePhaseSample.birthLaw cfg c).expect
    (fun birth => ((sample.seq tail).law cfg.graph (NodePhaseSample.created cfg c birth)).expect
      (fun choice => f (NodePhaseSample.trace cfg c bits encode birth (sampleExtract cfg bits encode choice.1)))) at hs
  simp_rw [inner] at hs
  have hm := Distribution.expect_map (NodePhaseSample.prefixLaw cfg c bits encode)
    (fun choice => NodePhaseSample.trace cfg c bits encode choice.1 choice.2) f
  rw [NodePhaseSample.prefix_trace_law] at hm
  have hp := Distribution.expect_sigma (NodePhaseSample.birthLaw cfg c)
    (NodePhaseSample.walkLaw cfg c bits encode)
    (fun choice => f (NodePhaseSample.trace cfg c bits encode choice.1 choice.2))
  exact hs.trans (hp.symm.trans hm.symm)

theorem flowSuffix_expect (c : Remaining → Bool) (f : cfg.Trace c → ℝ) :
    ((flowSuffix cfg bits tagBits encode tagEncode treeOr).law cfg.graph (NodePhaseFlow.colors cfg c)).expect
      (fun choice => f (birthTrace cfg bits tagBits encode tagEncode treeOr c choice.2)) =
      (cfg.tokenLaw c).expect f := by
  let flow := NodePhaseFlow.flowCode cfg
  let rest := birthSuffix cfg bits tagBits encode tagEncode treeOr
  have hs := choice_expect_seq cfg.graph flow rest (NodePhaseFlow.colors cfg c)
    (fun _ choice => f (birthTrace cfg bits tagBits encode tagEncode treeOr c choice))
  have hi (choice : flow.Choices) :
      (rest.law cfg.graph (flow.eval cfg.graph (NodePhaseFlow.colors cfg c) choice)).expect
        (fun choice => f (birthTrace cfg bits tagBits encode tagEncode treeOr c choice)) =
      (cfg.tokenLaw c).expect f := by
    rw [NodePhaseFlow.flow_eval]
    exact birthSuffix_expect cfg bits tagBits encode tagEncode treeOr c f
  simp_rw [hi] at hs
  exact hs.trans (Distribution.expect_const _ _)

/-- Every real full-phase observable of the extracted `(color,trace)` has
exactly the expectation prescribed by the finite phase kernel. Check, ACK
and keep choices are integrated using their actual normalized laws. -/
theorem outcome_expect (f : (Σ c, cfg.Trace c) → ℝ) :
    ((code cfg bits tagBits encode tagEncode treeOr).law cfg.graph (input cfg)).expect
      (fun choice => f (outcome cfg bits tagBits encode tagEncode treeOr choice)) = cfg.law.expect f := by
  let colorCode := NodePhase.colorProgram V
  let rest := flowSuffix cfg bits tagBits encode tagEncode treeOr
  let getColor := fun choice : colorCode.Choices => fun o => (choice (cfg.embed o)).down
  have hs := choice_expect_seq cfg.graph colorCode rest (input cfg)
    (fun colorChoice choice => f ⟨getColor colorChoice,
      birthTrace cfg bits tagBits encode tagEncode treeOr (getColor colorChoice) choice.2⟩)
  have hi (choice : colorCode.Choices) :
      (rest.law cfg.graph (colorCode.eval cfg.graph (input cfg) choice)).expect
        (fun restChoice => f ⟨getColor choice,
          birthTrace cfg bits tagBits encode tagEncode treeOr (getColor choice) restChoice.2⟩) =
      (cfg.tokenLaw (getColor choice)).expect (fun tr => f ⟨getColor choice,tr⟩) := by
    have hc : colorCode.eval cfg.graph (input cfg) choice = NodePhaseFlow.colors cfg (getColor choice) :=
      NodePhaseProbability.color_eval cfg.graph cfg.source cfg.embed cfg.source_outside choice
    rw [hc]
    exact flowSuffix_expect cfg bits tagBits encode tagEncode treeOr (getColor choice) (fun tr => f ⟨_,tr⟩)
  simp_rw [hi] at hs
  have hm := Distribution.expect_map (colorCode.law cfg.graph (input cfg)) getColor
    (fun c => (cfg.tokenLaw c).expect (fun tr => f ⟨c,tr⟩))
  rw [NodePhaseProbability.color_law cfg.graph (input cfg) cfg.embed cfg.embed_injective] at hm
  have hf := Distribution.expect_sigma (Coloring.fair (V := Remaining)) cfg.tokenLaw f
  exact hs.trans (hm.symm.trans hf.symm)

/-- The exact actual-program-to-phase-kernel probability refinement. -/
theorem outcome_law :
    ((code cfg bits tagBits encode tagEncode treeOr).law cfg.graph (input cfg)).map
      (outcome cfg bits tagBits encode tagEncode treeOr) = cfg.law := by
  apply LocalRandomness.distribution_eq_of_expect
  intro f
  rw [Distribution.expect_map]
  exact outcome_expect cfg bits tagBits encode tagEncode treeOr f

theorem outcome_positive (choice : Choices cfg bits tagBits encode tagEncode treeOr)
    (hp : 0 < ((code cfg bits tagBits encode tagEncode treeOr).law cfg.graph (input cfg)).weight choice) :
    0 < cfg.law.weight (outcome cfg bits tagBits encode tagEncode treeOr choice) := by
  letI : DecidableEq (Σ c, cfg.Trace c) := Classical.decEq _
  rw [← outcome_law cfg bits tagBits encode tagEncode treeOr]
  exact LocalTokenSupport.Distribution.positive_map_atom _ _ choice hp

end
end Congest.NodePhaseLaw
