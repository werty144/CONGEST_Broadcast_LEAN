import Congest.NodePhaseExpectation
import Congest.NodeAttemptRestoration
import Congest.ProgramDrift

/-! High-probability completion for the actual distributed attempt program. -/

namespace Congest.NodeAttemptProbability

open NetworkProgram NetworkProgram.Program Sampling NodeAttempt NodeMembership
noncomputable section
set_option maxHeartbeats 750000
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id] [LocalSlots.Labeling Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {k bits : ℕ}

/-- Transfer the mathematical phase contraction to the actual phase run on
its current per-node membership bits and arbitrary other local memory. -/
theorem construction_drift (hG : G.Connected) (source : Id)
    (r H R tokenBits tagBits : ℕ) (hn : 2 ≤ Fintype.card Id) (hr : 0 < r)
    (hrn : r ≤ Fintype.card Id) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (hpacking : ∀ W, (NodeAttemptRestoration.setup G source r H hn hr hrn hH neighbors).HasPacking W)
    (state : Global G (NodeAttempt.State Id k bits)) (hv : Valid G source state) :
    (constructionPhase (Fintype.card Id) r H R k bits tokenBits tagBits (by omega) hr hrn
      code encode tagEncode).expect G state (fun out => (count G source out : ℝ)) ≤
      (31/32) * (count G source state : ℝ) := by
  let S := NodeAttemptRestoration.setup G source r H hn hr hrn hH neighbors
  let W := asHierarchy G source state hv.2
  let cfg := S.phaseConfig W
  letI : DecidableRel cfg.graph.Adj := inferInstanceAs (DecidableRel G.Adj)
  letI (c : HierarchyKernel.NonSource W → Bool) : DecidablePred (fun v : Id => v ∈ cfg.blue c) :=
    fun _ => Classical.propDecidable _
  have hinput : (fun v => phaseInput (view G v) (state v)) = NodePhaseContract.initial cfg :=
    phaseInput_eq G source state hv
  have hobs (out : Global G (NodePhase.State Id r)) :
      count G source (fun v => phaseOutput code (view G v) (state v) (out v)) =
        NodePhaseSemantics.count cfg out := by
    rw [count_eq_filter]
    rfl
  have hexpect :
      (constructionPhase (Fintype.card Id) r H R k bits tokenBits tagBits (by omega) hr hrn
        code encode tagEncode).expect G state (fun out => (count G source out : ℝ)) =
        cfg.law.expect (fun w => ((Fintype.card (HierarchyKernel.NonSource W) - cfg.removed w.1 w.2 : ℕ) : ℝ)) := by
    rw [constructionPhase,expect_focus,hinput]
    simp_rw [hobs]
    exact NodePhaseExpectation.concrete_expected_count cfg tokenBits tagBits encode tagEncode R hG hR
  rw [hexpect,count_eq_remaining G source state hv.2]
  have hh := S.transition_contraction W (hpacking W)
  simpa only [HierarchyKernel.Setup.transition,Distribution.expect_map,S.remaining_next] using hh

/-- The actual construction loop inherits the finite multiplicative-drift
bound, with no abstract phase-kernel premise in the execution semantics. -/
theorem construction_failure (hG : G.Connected) (source : Id)
    (a r H R tokenBits tagBits : ℕ) (hn : 2 ≤ Fintype.card Id) (hr : 0 < r)
    (hrn : r ≤ Fintype.card Id) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (hpacking : ∀ W, (NodeAttemptRestoration.setup G source r H hn hr hrn hH neighbors).HasPacking W)
    (state : Global G (NodeAttempt.State Id k bits)) (hv : Valid G source state) :
    ((constructionPhase (Fintype.card Id) r H R k bits tokenBits tagBits (by omega) hr hrn
      code encode tagEncode).iterate (Parameters.phases a (Fintype.card Id))).expect G state
      (fun out => if 0 < count G source out then 1 else 0) ≤
      (Fintype.card Id : ℝ)^(-((a:ℝ)+1)) := by
  apply ProgramDrift.failure_bound G _ (Valid G source)
    (NodeAttemptRestoration.construction_valid G source (Fintype.card Id) r H R tokenBits tagBits
      (by omega) hr hrn code encode tagEncode) (count G source)
    (fun memory hmemory => construction_drift G hG source r H R tokenBits tagBits hn hr hrn hH
      neighbors hR code encode tagEncode hpacking memory hmemory) state hv
  · exact_mod_cast (show 0 < Fintype.card Id by omega)
  · exact_mod_cast count_le G source state
  · exact Parameters.phases_ge_log (by omega)


/-- The actual global membership check followed by guarded delivery returns
failure exactly when a non-source member still exists. -/
theorem suffix_failure (hG : G.Connected) (source : Id) (R cap duration total : ℕ)
    (hR : ∀ v, G.dist source v ≤ R)
    (state : Global G (NodeAttempt.State Id k bits)) (hflags : sourceFlags G source state)
    (choices : ((NodeAttempt.check k bits R).seq (guardedDelivery k bits cap duration total)).Choices) :
    (if NodeAttempt.success (view G source)
      (((NodeAttempt.check k bits R).seq (guardedDelivery k bits cap duration total)).eval G state choices source)
        then (0:ℝ) else 1) = if 0 < count G source state then 1 else 0 := by
  let checked := (NodeAttempt.check k bits R).eval G state choices.1
  have hcommon (v : Id) : (checked v).failed = (checked source).failed :=
    NodeAttemptInvariant.check_common G hG source R hR state choices.1 v source
  have hf : ((guardedDelivery k bits cap duration total).eval G checked choices.2 source).failed =
      (checked source).failed := congrArg (fun fields => fields.2.2)
    (NodeAttemptInvariant.guarded_fields G cap duration total checked source hcommon choices.2 source)
  have hc : (checked source).failed = true ↔ 0 < count G source state := by
    rw [NodeAttemptInvariant.check_failed_iff G hG source R hR state choices.1 source, count_eq_filter]
    have hflag (v : Id) : (state v).source = decide (v = source) := hflags v
    simp only [Finset.card_pos,Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and,hflag,
      decide_eq_false_iff_not]
  change (if !((guardedDelivery k bits cap duration total).eval G checked choices.2 source).failed
    then (0:ℝ) else 1) = _
  rw [hf]
  by_cases hh : (checked source).failed = true
  · simp [hh,hc.mp hh]
  · have hb : (checked source).failed = false := Bool.eq_false_iff.mpr hh
    have hn : ¬ 0 < count G source state := fun h => hh (hc.mpr h)
    simp only [hb,Bool.not_false,if_true,hn,if_false]

theorem suffix_expect_failure (hG : G.Connected) (source : Id) (R cap duration total : ℕ)
    (hR : ∀ v, G.dist source v ≤ R)
    (state : Global G (NodeAttempt.State Id k bits)) (hflags : sourceFlags G source state) :
    ((NodeAttempt.check k bits R).seq (guardedDelivery k bits cap duration total)).expect G state
      (fun result => if NodeAttempt.success (view G source) (result source) then 0 else 1) =
      if 0 < count G source state then 1 else 0 := by
  unfold Program.expect
  have he := expect_congr_positive
    (((NodeAttempt.check k bits R).seq (guardedDelivery k bits cap duration total)).law G state)
    (fun choices => if NodeAttempt.success (view G source)
      (((NodeAttempt.check k bits R).seq (guardedDelivery k bits cap duration total)).eval G state choices source)
      then (0:ℝ) else 1)
    (fun _ => if 0 < count G source state then 1 else 0)
    (fun choices _ => suffix_failure G hG source R cap duration total hR state hflags choices)
  exact he.trans (Distribution.expect_const _ _)

/-- A complete implemented attempt fails with probability at most
`n^(-(a+1))` whenever the guessed parameters provide the short-path packing
for each remaining set. The only initial invariant needed here is the
source flag: the actual first instruction resets the construction state. -/
theorem attempt_failure (hG : G.Connected) (source : Id)
    (a r H R guess tokenBits tagBits : ℕ) (hn : 2 ≤ Fintype.card Id) (hr : 0 < r)
    (hrn : r ≤ Fintype.card Id) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (hpacking : ∀ W, (NodeAttemptRestoration.setup G source r H hn hr hrn hH neighbors).HasPacking W)
    (state : Global G (NodeAttempt.State Id k bits)) (hflags : sourceFlags G source state) :
    (NodeAttempt.program a (Fintype.card Id) r H R guess k bits tokenBits tagBits (by omega) hr hrn
      code encode tagEncode).expect G state
      (fun result => if NodeAttempt.success (view G source) (result source) then 0 else 1) ≤
      (Fintype.card Id : ℝ)^(-((a:ℝ)+1)) := by
  let n := Fintype.card Id
  let cap := Parameters.cap n
  let duration := Parameters.deliveryRounds n H guess
  let total := Parameters.phases a n
  let body := constructionPhase n r H R k bits tokenBits tagBits (by omega) hr hrn code encode tagEncode
  let start : Global G (NodeAttempt.State Id k bits) :=
    fun v => {state v with member := true,tables := [],failed := false}
  have hstart : Valid G source start := ⟨hflags,rfl⟩
  have hbody : body.Correct G (Valid G source) (Valid G source) :=
    NodeAttemptRestoration.construction_valid G source n r H R tokenBits tagBits
    (by omega) hr hrn code encode tagEncode
  have heq : (NodeAttempt.program a n r H R guess k bits tokenBits tagBits (by omega) hr hrn
      code encode tagEncode).expect G state
        (fun result => if NodeAttempt.success (view G source) (result source) then 0 else 1) =
      (body.iterate total).expect G start (fun result => if 0 < count G source result then 1 else 0) := by
    rw [NodeAttempt.program,expect_seq]
    rw [expect_deterministic G NodeAttempt.reset state start (fun _ _ => rfl)]
    rw [expect_seq]
    unfold Program.expect
    apply expect_congr_positive
    intro choices hp
    have hv := correct_iterate G body (Valid G source) hbody total start hstart choices hp
    exact suffix_expect_failure G hG source R cap duration total hR _ hv.1
  rw [heq]
  exact construction_failure G hG source a r H R tokenBits tagBits hn hr hrn hH neighbors hR
    code encode tagEncode hpacking start hstart

end
end Congest.NodeAttemptProbability
