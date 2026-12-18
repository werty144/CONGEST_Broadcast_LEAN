import Congest.Restorable
import Congest.NodeMembership
import Congest.NodeAttemptInvariant
import Congest.NodePhaseSemantics
import Congest.NodePhaseContract
import Congest.NodeEncoding

/-! From the implemented phase contract to the complete attempt's delivery. -/

namespace Congest.NodeAttemptRestoration

open NetworkProgram NetworkProgram.Program NodeAttempt NodeMembership Restorable NodePayload
noncomputable section
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id] [LocalSlots.Labeling Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {k bits : ℕ}

def setup (source : Id) (r H : ℕ) (hn : 2 ≤ Fintype.card Id) (hr : 0 < r)
    (hrn : r ≤ Fintype.card Id) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u) :
    HierarchyKernel.Setup Id where
  graph := G
  source := source
  r := r
  H := H
  cap := Parameters.cap (Fintype.card Id)
  vertices_ge_two := hn
  r_pos := hr
  r_le_vertices := hrn
  H_pos := hH
  neighbors := neighbors
  cap_large := Parameters.cap_ge_log (by omega)

theorem construction_valid (source : Id) (n r H R tokenBits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits)) :
    (constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).Correct G
      (Valid G source) (Valid G source) := by
  intro state hv choices _hp
  constructor
  · intro v
    have hf := NodeAttemptInvariant.construction_fields G n r H R tokenBits tagBits hn hr hrn
      code encode tagEncode state choices v
    exact (congrArg (fun f => f.1.2.2) hf).trans (hv.1 v)
  · exact NodeAttemptInvariant.construction_source_kept G n r H R tokenBits tagBits hn hr hrn
      code encode tagEncode state choices source (by simpa using hv.1 source) hv.2

section Matched

variable {Remaining : Type u} [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : PhaseKernel.Config Id Remaining)
variable [DecidableRel cfg.graph.Adj]
local instance blueMembership (c : Remaining → Bool) :
    DecidablePred (fun v : Id => v ∈ cfg.blue c) := fun _ => Classical.propDecidable _

theorem matched_restores (state : Global cfg.graph (NodeAttempt.State Id k bits))
    (hbase : (↑cfg.baseVertices : Set Id) = active cfg.graph state)
    (phase : Global cfg.graph (NodePhase.State Id cfg.r))
    (color : Remaining → Bool) (trace : cfg.Trace color)
    (hp : 0 < cfg.law.weight ⟨color,trace⟩)
    (hmatch : NodePhaseSemantics.Matches cfg phase color trace hp)
    (payload : Fin k → Value bits) (guess : ℕ) (hk : k ≤ cfg.r*guess) :
    let code := NodePhaseInstallation.wireCode cfg
    let after := fun v => phaseOutput code (view cfg.graph v) (state v) (phase v)
    ∃ table : Table cfg.graph,
      (∀ v, (after v).tables = table v :: (state v).tables) ∧
      TableRestores cfg.graph cfg.cap (cfg.cap*(8*cfg.H+16*guess)) payload table
        (active cfg.graph state) (active cfg.graph after) := by
  let code := NodePhaseInstallation.wireCode cfg
  let reference := fun v => PhaseInstallation.payloadState code k bits cfg.cap
    (view cfg.graph v) (NodePhase.installation code (phase v)) ((state v).known)
  let table : Table cfg.graph := fun v => (reference v).records
  refine ⟨table,(fun _ => rfl),?_⟩
  have ha : (↑(cfg.remainingVertices color trace) : Set Id) =
      active cfg.graph (fun v => phaseOutput code (view cfg.graph v) (state v) (phase v)) := by
    ext v
    change v ∈ cfg.remainingVertices color trace ↔ (NodePhase.nextStatus (phase v)).member = true
    rw [hmatch.1 v]
    simp
  have hr := Restorable.table_of_installed cfg color trace hp payload reference
    (hmatch.2 k bits (fun v => (state v).known)) table (fun _ => rfl) guess hk
  rw [hbase,ha] at hr
  exact hr

end Matched

theorem construction_restores (hG : G.Connected) (source : Id)
    (r H R guess tokenBits tagBits : ℕ) (hn : 2 ≤ Fintype.card Id) (hr : 0 < r)
    (hrn : r ≤ Fintype.card Id) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u)
    (hR : ∀ v, G.dist source v ≤ R)
    (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (payload : Fin k → Value bits) (hk : k ≤ r*guess)
    (state : Global G (NodeAttempt.State Id k bits)) (hv : Valid G source state)
    (choices : (constructionPhase (Fintype.card Id) r H R k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).Choices)
    (hp : 0 < ((constructionPhase (Fintype.card Id) r H R k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).law G state).weight choices) :
    let after := (constructionPhase (Fintype.card Id) r H R k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).eval G state choices
    ∃ table : Table G,
      (∀ v, (after v).tables = table v :: (state v).tables) ∧
      TableRestores G (Parameters.cap (Fintype.card Id))
        (Parameters.deliveryRounds (Fintype.card Id) H guess) payload table
        (active G state) (active G after) := by
  let S := setup G source r H hn hr hrn hH neighbors
  let W := asHierarchy G source state hv.2
  let cfg := S.phaseConfig W
  letI : DecidableRel cfg.graph.Adj := inferInstanceAs (DecidableRel G.Adj)
  let raw := unframeChoices (NodeAttempt.State Id k bits)
    (NodePhase.concrete (Fintype.card Id) r H R tokenBits tagBits (by omega) hr hrn encode tagEncode)
    choices.2.1
  have hinput : (fun v => phaseInput (view G v) (state v)) = NodePhaseContract.initial cfg := by
    exact phaseInput_eq G source state hv
  have hraw := FocusProbability.positive_focus G phaseInput
    (phaseOutput (NodeEncoding.code LocalSlots.Labeling.id r))
    (NodePhase.concrete (Fintype.card Id) r H R tokenBits tagBits (by omega) hr hrn encode tagEncode)
    state choices hp
  rw [hinput] at hraw
  obtain ⟨color,trace,hpositive,hmatch⟩ := NodePhaseContract.exists_contract cfg tokenBits tagBits
    encode tagEncode R hG hR raw hraw
  have hbase : (↑cfg.baseVertices : Set Id) = active G state := by
    change (↑(S.phaseConfig W).baseVertices : Set Id) = _
    rw [S.baseVertices_eq W]
    ext v
    exact mem_members G state v
  have hrestore := matched_restores cfg state hbase _ color trace hpositive hmatch payload guess hk
  simp only [constructionPhase,eval_focus]
  rw [hinput]
  exact hrestore

/-- A successful implemented attempt broadcasts the original values at every
node. No path-packing assumption is needed for correctness. -/
theorem success_delivers (hG : G.Connected) (source : Id)
    (a r H R guess tokenBits tagBits : ℕ) (hn : 2 ≤ Fintype.card Id) (hr : 0 < r)
    (hrn : r ≤ Fintype.card Id) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u)
    (hR : ∀ v, G.dist source v ≤ R)
    (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (payload : Fin k → Value bits) (hk : k ≤ r*guess)
    (state : Global G (NodeAttempt.State Id k bits))
    (hflags : sourceFlags G source state) (hcorrect : NodeAttemptInvariant.Correct G state payload)
    (hknown : ∀ p, (state source).known p = some (payload p))
    (choices : (NodeAttempt.program a (Fintype.card Id) r H R guess k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).Choices)
    (hp : 0 < ((NodeAttempt.program a (Fintype.card Id) r H R guess k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).law G state).weight choices)
    (hsuccess : ((NodeAttempt.program a (Fintype.card Id) r H R guess k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).eval G state choices source).failed = false) :
    ∀ v p, ((NodeAttempt.program a (Fintype.card Id) r H R guess k bits tokenBits tagBits
      (by omega) hr hrn (NodeEncoding.code LocalSlots.Labeling.id r) encode tagEncode).eval G state choices v).known p =
        some (payload p) := by
  let n := Fintype.card Id
  let cap := Parameters.cap n
  let duration := Parameters.deliveryRounds n H guess
  let count := Parameters.phases a n
  let code := NodeEncoding.code (LocalSlots.Labeling.id : Id ↪ ℕ) r
  let body := constructionPhase n r H R k bits tokenBits tagBits (by omega) hr hrn code encode tagEncode
  let start := (NodeAttempt.reset (Id := Id) (k := k) (payloadBits := bits)).eval G state choices.1
  let built := (body.iterate count).eval G start choices.2.1
  let checked := (NodeAttempt.check k bits R).eval G built choices.2.2.1
  have hstart : Valid G source start := ⟨hflags,rfl⟩
  have hp0 := (positive_seq G NodeAttempt.reset _ state choices hp).2
  have hp1 := (positive_seq G (body.iterate count) _ start choices.2 hp0).1
  have hbuild := Restorable.construction_iterate G cap duration payload body (Valid G source)
    (construction_valid G source n r H R tokenBits tagBits (by omega) hr hrn code encode tagEncode)
    (fun memory hmemory coins hcoins =>
      construction_restores G hG source r H R guess tokenBits tagBits hn hr hrn hH neighbors hR
        encode tagEncode payload hk memory hmemory coins hcoins)
    start hstart (reset_certificate G cap duration payload state choices.1) count choices.2.1 hp1
  have hcheckedcert : ConstructionCertificate G cap duration payload count checked := by
    simpa only [checked,NodeAttempt.check,eval_focus,ConstructionCertificate,Stores,active]
      using hbuild.2
  have hfields (v : Id) := NodeAttemptInvariant.construction_iterate_fields G n r H R tokenBits tagBits
    (by omega) hr hrn code encode tagEncode count start choices.2.1 v
  have hcheckedknown (v : Id) : (checked v).known = (state v).known :=
    (congrArg (fun f => f.2.1) (NodeAttemptInvariant.check_fields G R built choices.2.2.1 v)).trans
      (congrArg (fun f => f.2.1) (hfields v))
  have hcheckedcorrect : Restorable.Correct G checked payload := by
    intro v p value hh
    exact hcorrect v p value (by rwa [← hcheckedknown v])
  have hcommon (v : Id) : (checked v).failed = (checked source).failed :=
    NodeAttemptInvariant.check_common G hG source R hR built choices.2.2.1 v source
  have hfail : (checked source).failed = false := by
    have hf := congrArg (fun f => f.2.2)
      (NodeAttemptInvariant.guarded_fields G cap duration count checked source hcommon choices.2.2.2 source)
    exact hf.symm.trans hsuccess
  have hactive : ∀ v, (checked v).failed = false := fun v => (hcommon v).trans hfail
  have hcheckedknows : KnownAt G checked payload (active G checked) := by
    intro v hm p
    have hmember : (built v).member = true := by
      simpa only [active,Set.mem_setOf_eq,checked,NodeAttempt.check,eval_focus] using hm
    have hvs : v = source := by
      by_contra hne
      have hsource : (built v).source = false := by
        rw [hbuild.1.1 v]
        exact decide_eq_false hne
      have hf := (NodeAttemptInvariant.check_failed_iff G hG source R hR built choices.2.2.1 source).mpr
        ⟨v,hmember,hsource⟩
      change (checked source).failed = true at hf
      simp only [hfail,Bool.false_eq_true] at hf
    subst v
    rw [hcheckedknown]
    exact hknown p
  have hdelivery := certified_delivery G cap duration count payload checked hcheckedcert hcheckedcorrect
    hcheckedknows (NodeAttemptInvariant.guardedChoices cap duration count choices.2.2.2)
  change ∀ v p, ((guardedDelivery k bits cap duration count).eval G checked choices.2.2.2 v).known p = _
  rw [NodeAttemptInvariant.guarded_active G cap duration count checked hactive]
  exact fun v p => hdelivery v (Set.mem_univ v) p

end
end Congest.NodeAttemptRestoration
