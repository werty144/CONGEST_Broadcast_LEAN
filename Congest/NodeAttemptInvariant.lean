import Congest.NodeAttempt
import Congest.NodePhaseInvariant
import Congest.FocusProbability

/-! Structural and payload-safety invariants of the actual attempt program. -/

namespace Congest.NodeAttemptInvariant

open NetworkProgram NetworkProgram.Program NodeAttempt NodePayload

universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {k bits : ℕ}

def immutable (view : View Id) (memory : NodeAttempt.State Id k bits view) :=
  (memory.input,memory.depth,memory.source)

def constructionFields (view : View Id) (memory : NodeAttempt.State Id k bits view) :=
  (immutable view memory,memory.known,memory.failed)

def deliveryFields (view : View Id) (memory : NodeAttempt.State Id k bits view) :=
  (immutable view memory,memory.member,memory.failed)

def Correct (state : Global G (NodeAttempt.State Id k bits)) (payload : Fin k → Value bits) : Prop :=
  ∀ v packet value, (state v).known packet = some value → value = payload packet

def Keeps (initial final : Global G (NodeAttempt.State Id k bits)) : Prop :=
  ∀ v packet value, (initial v).known packet = some value → (final v).known packet = some value

theorem iterate_invariant {S : View Id → Type u} (program : Program Id S S)
    (Inv : Global G S → Prop)
    (hstep : ∀ state, Inv state → ∀ choices, Inv (program.eval G state choices))
    (count : ℕ) (state : Global G S) (hinitial : Inv state)
    (choices : (program.iterate count).Choices) : Inv ((program.iterate count).eval G state choices) := by
  induction count with
  | zero => exact hinitial
  | succ count ih => exact hstep _ (ih choices.1) choices.2

theorem construction_fields
    (n r H R tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (state : Global G (NodeAttempt.State Id k bits))
    (choices : (constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).Choices)
    (v : Id) :
    constructionFields (view G v)
      ((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices v) =
      constructionFields (view G v) (state v) := by
  simp only [constructionPhase, eval_focus, phaseOutput, constructionFields, immutable]

theorem construction_iterate_fields
    (n r H R tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : ((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).iterate count).Choices)
    (v : Id) :
    constructionFields (view G v)
      (((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).iterate count).eval G state choices v) =
      constructionFields (view G v) (state v) :=
  NodePhase.iterate_field G _ constructionFields
    (fun state choices v => construction_fields G n r H R tokenBits tagBits hn hr hrn code encode tagEncode state choices v)
    count state choices v

theorem construction_source_kept
    (n r H R tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (state : Global G (NodeAttempt.State Id k bits))
    (choices : (constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).Choices)
    (v : Id) (hs : (state v).source = true) (hm : (state v).member = true) :
    ((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices v).member = true := by
  simp only [constructionPhase,eval_focus,phaseOutput]
  exact NodePhase.program_source_kept G n r H (Parameters.cap n) tokenBits tagBits hn hr hrn
    encode tagEncode (BooleanFlood.program Id R) (fun v => phaseInput (view G v) (state v)) _ v hs hm

theorem construction_iterate_source_kept
    (n r H R tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : ((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).iterate count).Choices)
    (v : Id) (hs : (state v).source = true) (hm : (state v).member = true) :
    (((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).iterate count).eval G state choices v).member = true := by
  induction count with
  | zero => exact hm
  | succ count ih =>
      apply construction_source_kept G n r H R tokenBits tagBits hn hr hrn code encode tagEncode _ choices.2 v
      · have hf := construction_iterate_fields G n r H R tokenBits tagBits hn hr hrn code encode tagEncode
          count state choices.1 v
        have hsource := congrArg (fun fields => fields.1.2.2) hf
        exact hsource.trans hs
      · exact ih choices.1

theorem check_fields (R : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : (NodeAttempt.check (Id := Id) k bits R).Choices) (v : Id) :
    (immutable (view G v) ((NodeAttempt.check k bits R).eval G state choices v),
      ((NodeAttempt.check k bits R).eval G state choices v).known,
      ((NodeAttempt.check k bits R).eval G state choices v).member) =
      (immutable (view G v) (state v),(state v).known,(state v).member) := by
  simp only [NodeAttempt.check,eval_focus,immutable]

theorem check_failed_iff (hG : G.Connected) (source : Id) (R : ℕ)
    (hR : ∀ v, G.dist source v ≤ R) (state : Global G (NodeAttempt.State Id k bits))
    (choices : (NodeAttempt.check (Id := Id) k bits R).Choices) (v : Id) :
    ((NodeAttempt.check k bits R).eval G state choices v).failed = true ↔
      ∃ u, (state u).member = true ∧ (state u).source = false := by
  simp only [NodeAttempt.check,eval_focus]
  rw [BooleanFlood.correct G hG source R hR]
  simp only [Bool.and_eq_true, Bool.not_eq_true_eq_eq_false]

theorem check_common (hG : G.Connected) (source : Id) (R : ℕ)
    (hR : ∀ v, G.dist source v ≤ R) (state : Global G (NodeAttempt.State Id k bits))
    (choices : (NodeAttempt.check (Id := Id) k bits R).Choices) (u v : Id) :
    ((NodeAttempt.check k bits R).eval G state choices u).failed =
      ((NodeAttempt.check k bits R).eval G state choices v).failed := by
  apply Bool.eq_iff_iff.mpr
  rw [check_failed_iff G hG source R hR, check_failed_iff G hG source R hR]

theorem delivery_fields (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : (deliveryPhase (Id := Id) k bits cap duration).Choices) (v : Id) :
    deliveryFields (view G v) ((deliveryPhase k bits cap duration).eval G state choices v) =
      deliveryFields (view G v) (state v) := by
  simp only [deliveryPhase,eval_focus,deliveryOutput,deliveryFields,immutable]

theorem delivery_correct (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits) (hcorrect : Correct G state payload)
    (choices : (deliveryPhase (Id := Id) k bits cap duration).Choices) :
    Correct G ((deliveryPhase k bits cap duration).eval G state choices) payload := by
  have hp := NodePayload.execution_correct G
    (fun v => deliveryInput cap (view G v) (state v)) payload hcorrect duration
  simpa only [Correct,deliveryPhase,eval_focus,deliveryOutput,NodePayload.run_refines] using hp

theorem delivery_keeps (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : (deliveryPhase (Id := Id) k bits cap duration).Choices) :
    Keeps G state ((deliveryPhase k bits cap duration).eval G state choices) := by
  intro v packet value hknown
  simp only [deliveryPhase,eval_focus,deliveryOutput,NodePayload.run_refines]
  exact NodePayload.execution_keeps G (fun v => deliveryInput cap (view G v) (state v)) duration v packet value hknown

theorem delivery_iterate_fields (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : ((deliveryPhase (Id := Id) k bits cap duration).iterate count).Choices) (v : Id) :
    deliveryFields (view G v) (((deliveryPhase k bits cap duration).iterate count).eval G state choices v) =
      deliveryFields (view G v) (state v) :=
  NodePhase.iterate_field G _ deliveryFields (fun state choices v => delivery_fields G cap duration state choices v)
    count state choices v

theorem delivery_iterate_correct (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits) (hcorrect : Correct G state payload)
    (choices : ((deliveryPhase (Id := Id) k bits cap duration).iterate count).Choices) :
    Correct G (((deliveryPhase k bits cap duration).iterate count).eval G state choices) payload :=
  iterate_invariant G _ (fun state => Correct G state payload)
    (fun state hs choices => delivery_correct G cap duration state payload hs choices) count state hcorrect choices

theorem delivery_iterate_keeps (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : ((deliveryPhase (Id := Id) k bits cap duration).iterate count).Choices) :
    Keeps G state (((deliveryPhase k bits cap duration).iterate count).eval G state choices) := by
  induction count with
  | zero => exact fun _ _ _ h => h
  | succ count ih =>
      intro v packet value hk
      exact delivery_keeps G cap duration _ choices.2 v packet value (ih choices.1 v packet value hk)

def guardedChoices (cap duration count : ℕ)
    (choices : (guardedDelivery (Id := Id) k bits cap duration count).Choices) :
    ((deliveryPhase (Id := Id) k bits cap duration).iterate count).Choices :=
  unfreezeChoices ((deliveryPhase k bits cap duration).iterate count)
    (unframeChoices (NodeAttempt.State Id k bits)
      (freeze ((deliveryPhase k bits cap duration).iterate count)) choices.2.1)

theorem guarded_active (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (hactive : ∀ v, (state v).failed = false)
    (choices : (guardedDelivery (Id := Id) k bits cap duration count).Choices) :
    (guardedDelivery k bits cap duration count).eval G state choices =
      ((deliveryPhase k bits cap duration).iterate count).eval G state (guardedChoices cap duration count choices) := by
  simp only [guardedDelivery,eval_focus]
  have hin : (fun v => ((state v).failed,state v)) = fun v => (false,state v) := by
    funext v
    rw [hactive]
  rw [hin,eval_freeze_active]
  rfl

theorem guarded_failed (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (hfailed : ∀ v, (state v).failed = true)
    (choices : (guardedDelivery (Id := Id) k bits cap duration count).Choices) :
    (guardedDelivery k bits cap duration count).eval G state choices = state := by
  simp only [guardedDelivery,eval_focus]
  rw [eval_freeze_halted G _ _ hfailed]

theorem guarded_fields (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (source : Id) (hcommon : ∀ v, (state v).failed = (state source).failed)
    (choices : (guardedDelivery (Id := Id) k bits cap duration count).Choices) (v : Id) :
    deliveryFields (view G v) ((guardedDelivery k bits cap duration count).eval G state choices v) =
      deliveryFields (view G v) (state v) := by
  cases hs : (state source).failed with
  | false =>
      rw [guarded_active G cap duration count state (fun v => (hcommon v).trans hs)]
      exact delivery_iterate_fields G cap duration count state _ v
  | true => rw [guarded_failed G cap duration count state (fun v => (hcommon v).trans hs)]

theorem guarded_correct (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (source : Id) (hcommon : ∀ v, (state v).failed = (state source).failed)
    (payload : Fin k → Value bits) (hcorrect : Correct G state payload)
    (choices : (guardedDelivery (Id := Id) k bits cap duration count).Choices) :
    Correct G ((guardedDelivery k bits cap duration count).eval G state choices) payload := by
  cases hs : (state source).failed with
  | false =>
      rw [guarded_active G cap duration count state (fun v => (hcommon v).trans hs)]
      exact delivery_iterate_correct G cap duration count state payload hcorrect _
  | true => rwa [guarded_failed G cap duration count state (fun v => (hcommon v).trans hs)]

theorem guarded_keeps (cap duration count : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (source : Id) (hcommon : ∀ v, (state v).failed = (state source).failed)
    (choices : (guardedDelivery (Id := Id) k bits cap duration count).Choices) :
    Keeps G state ((guardedDelivery k bits cap duration count).eval G state choices) := by
  cases hs : (state source).failed with
  | false =>
      rw [guarded_active G cap duration count state (fun v => (hcommon v).trans hs)]
      exact delivery_iterate_keeps G cap duration count state _
  | true =>
      rw [guarded_failed G cap duration count state (fun v => (hcommon v).trans hs)]
      exact fun _ _ _ h => h

theorem check_success_iff (hG : G.Connected) (source : Id) (R : ℕ)
    (hR : ∀ v, G.dist source v ≤ R) (state : Global G (NodeAttempt.State Id k bits))
    (hsource : ∀ v, (state v).source = decide (v = source))
    (choices : (NodeAttempt.check (Id := Id) k bits R).Choices) (v : Id) :
    ((NodeAttempt.check k bits R).eval G state choices v).failed = false ↔
      ∀ u, (state u).member = true → u = source := by
  rw [Bool.eq_false_iff]
  have hf := check_failed_iff G hG source R hR state choices v
  constructor
  · intro hn u hu
    by_contra hne
    have hs : (state u).source = false := by simp only [hsource, decide_eq_false_iff_not]; exact hne
    exact hn (hf.mpr ⟨u,hu,hs⟩)
  · intro hall hh
    obtain ⟨u,hu,hs⟩ := hf.mp hh
    have he := hall u hu
    simp only [hsource,he,decide_true] at hs
    cases hs

/-- The immutable bootstrap data survives every actual phase and delivery;
the final failed flag is common at all nodes. -/
theorem program_fields (hG : G.Connected) (source : Id)
    (a n r H R guess tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (state : Global G (NodeAttempt.State Id k bits))
    (choices : (NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).Choices) :
    (∀ v, immutable (view G v)
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices v) =
        immutable (view G v) (state v)) ∧
    (∀ u v,
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices u).failed =
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices v).failed) ∧
    (∀ v, (state v).source = true →
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices v).member = true) := by
  let begin := (NodeAttempt.reset (Id := Id) (k := k) (payloadBits := bits)).eval G state choices.1
  let built := ((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).iterate
    (Parameters.phases a n)).eval G begin choices.2.1
  let checked := (NodeAttempt.check k bits R).eval G built choices.2.2.1
  have hbuild (v : Id) : constructionFields (view G v) (built v) = constructionFields (view G v) (begin v) :=
    construction_iterate_fields G n r H R tokenBits tagBits hn hr hrn code encode tagEncode
      (Parameters.phases a n) begin choices.2.1 v
  have hcheck (v : Id) := check_fields G R built choices.2.2.1 v
  have hcommon (v : Id) : (checked v).failed = (checked source).failed :=
    check_common G hG source R hR built choices.2.2.1 v source
  have hdelivery (v : Id) := guarded_fields G (Parameters.cap n)
    (Parameters.deliveryRounds n H guess) (Parameters.phases a n) checked source hcommon choices.2.2.2 v
  constructor
  · intro v
    exact (congrArg Prod.fst (hdelivery v)).trans
      ((congrArg Prod.fst (hcheck v)).trans (congrArg Prod.fst (hbuild v)))
  constructor
  · intro u v
    exact (congrArg (fun fields => fields.2.2) (hdelivery u)).trans
      ((hcommon u).trans ((hcommon v).symm.trans
        (congrArg (fun fields => fields.2.2) (hdelivery v)).symm))
  · intro v hs
    have hmember : (built v).member = true :=
      construction_iterate_source_kept G n r H R tokenBits tagBits hn hr hrn code encode tagEncode
        (Parameters.phases a n) begin choices.2.1 v hs rfl
    exact (congrArg (fun fields => fields.2.1) (hdelivery v)).trans
      ((congrArg (fun fields => fields.2.2) (hcheck v)).trans hmember)

/-- Packet values remain authentic on every execution, and every value
already received before an attempt remains available afterward. -/
theorem program_safety (hG : G.Connected) (source : Id)
    (a n r H R guess tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (state : Global G (NodeAttempt.State Id k bits)) (payload : Fin k → Value bits)
    (hcorrect : Correct G state payload)
    (choices : (NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).Choices) :
    Correct G ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices) payload ∧
    Keeps G state ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices) := by
  let begin := (NodeAttempt.reset (Id := Id) (k := k) (payloadBits := bits)).eval G state choices.1
  let built := ((constructionPhase n r H R k bits tokenBits tagBits hn hr hrn code encode tagEncode).iterate
    (Parameters.phases a n)).eval G begin choices.2.1
  let checked := (NodeAttempt.check k bits R).eval G built choices.2.2.1
  have hbuild (v : Id) : (built v).known = (state v).known :=
    congrArg (fun fields => fields.2.1)
      (construction_iterate_fields G n r H R tokenBits tagBits hn hr hrn code encode tagEncode
        (Parameters.phases a n) begin choices.2.1 v)
  have hchecked (v : Id) : (checked v).known = (state v).known :=
    (congrArg (fun fields => fields.2.1) (check_fields G R built choices.2.2.1 v)).trans (hbuild v)
  have hc : Correct G checked payload := by
    intro v packet value hvalue
    exact hcorrect v packet value (by rwa [← hchecked v])
  have hcommon (v : Id) : (checked v).failed = (checked source).failed :=
    check_common G hG source R hR built choices.2.2.1 v source
  refine ⟨guarded_correct G (Parameters.cap n) (Parameters.deliveryRounds n H guess)
    (Parameters.phases a n) checked source hcommon payload hc choices.2.2.2,?_⟩
  intro v packet value hvalue
  exact guarded_keeps G (Parameters.cap n) (Parameters.deliveryRounds n H guess)
    (Parameters.phases a n) checked source hcommon choices.2.2.2 v packet value
    (by rwa [hchecked v])

theorem program_source_known (hG : G.Connected) (source : Id)
    (a n r H R guess tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (state : Global G (NodeAttempt.State Id k bits)) (payload : Fin k → Value bits)
    (hcorrect : Correct G state payload) (hknown : ∀ packet, (state source).known packet = some (payload packet))
    (choices : (NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).Choices) :
    ∀ packet,
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices source).known packet =
        some (payload packet) :=
  fun packet => (program_safety G hG source a n r H R guess tokenBits tagBits hn hr hrn hR
    code encode tagEncode state payload hcorrect choices).2 source packet (payload packet) (hknown packet)

theorem fallback_fields (R : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : (NodeAttempt.fallback (Id := Id) k bits R).Choices) (v : Id) :
    immutable (view G v) ((NodeAttempt.fallback k bits R).eval G state choices v) =
      immutable (view G v) (state v) ∧
    ((NodeAttempt.fallback k bits R).eval G state choices v).member = (state v).member ∧
    ((NodeAttempt.fallback k bits R).eval G state choices v).failed = false := by
  simp only [NodeAttempt.fallback,eval_focus,immutable]
  trivial

/-- With the canonical immutable BFS/input data, the actual fallback
delivers every original packet and reports the same success everywhere. -/
theorem fallback_correct (hG : G.Connected) (source : Id) (R : ℕ)
    (hR : ∀ v, G.dist source v ≤ R) (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits)
    (hdepth : ∀ v, (state v).depth = G.dist source v)
    (hinput : ∀ v, (state v).input = if v = source then some payload else none)
    (choices : (NodeAttempt.fallback (Id := Id) k bits R).Choices) :
    ∀ v packet, ((NodeAttempt.fallback k bits R).eval G state choices v).known packet = some (payload packet) := by
  have hin : (fun v => (⟨(state v).depth,(state v).input⟩ : NodeFallback.Seed k bits)) =
      NodeFallback.seed G source k bits payload := by
    funext v
    simp only [NodeFallback.seed,hdepth,hinput]
  simp only [NodeAttempt.fallback,eval_focus]
  rw [hin]
  exact NodeFallback.correct G source k bits hG R hR payload _

end Congest.NodeAttemptInvariant
