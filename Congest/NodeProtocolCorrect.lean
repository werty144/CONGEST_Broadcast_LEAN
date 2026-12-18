import Congest.NodeProtocol
import Congest.NodeAttemptInvariant
import Congest.ControlInvariant
import Congest.NodeAttemptRestoration

/-! Payload correctness and actual completion of the complete local protocol. -/

namespace Congest.NodeProtocolCorrect

open NetworkProgram NetworkProgram.Program NodePayload

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

noncomputable section
universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k bits : ℕ} (source : V) (payload : Fin k → Value bits)

/-- Immutable bootstrap information and authentic retained payload values. -/
structure Invariant (state : Global G (NodeAttempt.State V k bits)) : Prop where
  input_eq : ∀ v, (state v).input = if v = source then some payload else none
  depth_eq : ∀ v, (state v).depth = G.dist source v
  source_eq : ∀ v, (state v).source = decide (v = source)
  correct : NodeAttemptInvariant.Correct G state payload
  source_known : ∀ packet, (state source).known packet = some (payload packet)

def Ready (state : Global G (NodeAttempt.State V k bits)) : Prop :=
  ∀ v packet, (state v).known packet = some (payload packet)

def ReadyAt (v : V) (memory : NodeAttempt.State V k bits (view G v)) : Prop :=
  ∀ packet, memory.known packet = some (payload packet)

/-- The canonical post-BFS state. Each node receives only its own learned
BFS depth and source-only initial payload. -/
def initial (data : RunParameters.Data) (bfs bits : ℕ) (source : V)
    (payload : Fin (data).k → Value bits) :
    Global G (ControlLoop.Memory (NodeAttempt.State V (data).k bits)) := fun v =>
  NodeProtocol.initial data bfs bits (view G v) (G.dist source v)
    (if v = source then some payload else none)

theorem initial_invariant (data : RunParameters.Data) (bfs bits : ℕ) (source : V)
    (payload : Fin (data).k → Value bits) :
    Invariant G source payload (fun v => (initial G data bfs bits source payload v).core) := by
  constructor
  · intro v; rfl
  · intro v; rfl
  · intro v
    by_cases hv : v = source <;>
      simp [initial,NodeProtocol.initial,NodeAttempt.initial,hv]
  · intro v packet value hvalue
    by_cases hv : v = source
    · simpa [initial,NodeProtocol.initial,NodeAttempt.initial,hv] using hvalue.symm
    · simp [initial,NodeProtocol.initial,NodeAttempt.initial,hv] at hvalue
  · intro packet
    simp [initial,NodeProtocol.initial,NodeAttempt.initial]

theorem initial_valid (data : RunParameters.Data) (bfs bits : ℕ) (source : V)
    (payload : Fin (data).k → Value bits) :
    ControlInvariant.Valid G source (Invariant G source payload) (Ready G payload)
      (initial G data bfs bits source payload) := by
  refine ⟨?_,initial_invariant G data bfs bits source payload,?_⟩
  · intro u v; rfl
  · intro h
    change false = true at h
    cases h

theorem attempt_invariant (hG : G.Connected)
    (a n r H R guess tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token V r → ℕ) (encode : NodePhase.Token V r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token V r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (state : Global G (NodeAttempt.State V k bits)) (hinv : Invariant G source payload state)
    (choices : (NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).Choices) :
    Invariant G source payload
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices) ∧
    (∀ v, NodeAttempt.success (view G v)
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices v) =
      NodeAttempt.success (view G source)
      ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices source)) := by
  have hf := NodeAttemptInvariant.program_fields G hG source a n r H R guess tokenBits tagBits
    hn hr hrn hR code encode tagEncode state choices
  have hs := NodeAttemptInvariant.program_safety G hG source a n r H R guess tokenBits tagBits
    hn hr hrn hR code encode tagEncode state payload hinv.correct choices
  constructor
  · constructor
    · intro v
      exact (congrArg Prod.fst (hf.1 v)).trans (hinv.input_eq v)
    · intro v
      exact (congrArg (fun x => x.2.1) (hf.1 v)).trans (hinv.depth_eq v)
    · intro v
      exact (congrArg (fun x => x.2.2) (hf.1 v)).trans (hinv.source_eq v)
    · exact hs.1
    · intro packet
      exact hs.2 source packet (payload packet) (hinv.source_known packet)
  · intro v
    exact congrArg Bool.not (hf.2.1 v source)

/-- The attempt's proved success implication composes with unconditional
payload safety and common success flags. -/
theorem attempt_contract_of_success (hG : G.Connected)
    (a n r H R guess tokenBits tagBits : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (hR : ∀ v, G.dist source v ≤ R)
    (code : NodePhase.Token V r → ℕ) (encode : NodePhase.Token V r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token V r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (hdelivers : ∀ state, Invariant G source payload state → ∀ choices,
      0 < ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).law G state).weight choices →
      NodeAttempt.success (view G source)
        ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices source) = true →
      Ready G payload
        ((NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode).eval G state choices)) :
    ControlInvariant.BodyContract G source (Invariant G source payload) (Ready G payload)
      (NodeAttempt.program a n r H R guess k bits tokenBits tagBits hn hr hrn code encode tagEncode)
      NodeAttempt.success := by
  intro state hinv choices hp
  have h := attempt_invariant G source payload hG a n r H R guess tokenBits tagBits hn hr hrn
    hR code encode tagEncode state hinv choices
  exact ⟨h.1,h.2,hdelivers state hinv choices hp⟩

/-- The actual deterministic fallback is always correct and announces
success at every node, for arbitrary previous-attempt memory. -/
theorem fallback_contract (hG : G.Connected) (R : ℕ) (hR : ∀ v, G.dist source v ≤ R) :
    ControlInvariant.BodyContract G source (Invariant G source payload) (Ready G payload)
      (NodeAttempt.fallback k bits R) NodeAttempt.success := by
  intro state hinv choices _hp
  have hf := NodeAttemptInvariant.fallback_fields G R state choices
  have hd := NodeAttemptInvariant.fallback_correct G hG source R hR state payload
    hinv.depth_eq hinv.input_eq choices
  refine ⟨?_,?_,fun _ => hd⟩
  · constructor
    · intro v; exact (congrArg Prod.fst (hf v).1).trans (hinv.input_eq v)
    · intro v; exact (congrArg (fun x => x.2.1) (hf v).1).trans (hinv.depth_eq v)
    · intro v; exact (congrArg (fun x => x.2.2) (hf v).1).trans (hinv.source_eq v)
    · intro v packet value hvalue
      rw [hd v packet] at hvalue
      exact Option.some.inj hvalue.symm
    · exact hd source
  · intro v
    simp only [NodeAttempt.success,(hf v).2.2,(hf source).2.2]

theorem fallback_success (R : ℕ) (state : Global G (NodeAttempt.State V k bits))
    (choices : (NodeAttempt.fallback (Id := V) k bits R).Choices) :
    NodeAttempt.success (view G source) ((NodeAttempt.fallback k bits R).eval G state choices source) = true := by
  simp only [NodeAttempt.success,(NodeAttemptInvariant.fallback_fields G R state choices source).2.2,
    Bool.not_false]


/-- Success of the implemented hierarchy and reverse payload delivery is
now discharged by the complete phase/stack proof. -/
theorem regular_contract (hG : G.Connected)
    (a r H R guess tokenBits tagBits : ℕ) (hn : 2 ≤ Fintype.card V) (hr : 0 < r)
    (hrn : r ≤ Fintype.card V) (hH : 0 < H) (neighbors : ∀ v, ∃ u, G.Adj v u)
    (hR : ∀ v, G.dist source v ≤ R) (ids : V ↪ ℕ)
    (encode : NodePhase.Token V r ↪ Fin (2^tokenBits))
    (tagEncode : (NodePhase.Token V r × NodePhase.Tag r) ↪ Fin (2^tagBits))
    (hk : k ≤ r*guess) :
    ControlInvariant.BodyContract G source (Invariant G source payload) (Ready G payload)
      (NodeAttempt.program a (Fintype.card V) r H R guess k bits tokenBits tagBits
        (by omega) hr hrn (NodeEncoding.code ids r) encode tagEncode) NodeAttempt.success := by
  letI : LocalSlots.Labeling V := ⟨ids⟩
  apply attempt_contract_of_success G source payload hG a (Fintype.card V) r H R guess
    tokenBits tagBits (by omega) hr hrn hR (NodeEncoding.code ids r) encode tagEncode
  intro state hinv choices hp hs
  exact NodeAttemptRestoration.success_delivers G hG source a r H R guess tokenBits tagBits
    hn hr hrn hH neighbors hR encode tagEncode payload hk state hinv.source_eq hinv.correct
    hinv.source_known choices hp (by simpa only [NodeAttempt.success,Bool.not_eq_true_eq_eq_false] using hs)


/-- Reading the completed payload buffers from the generic controller
invariant, before specializing the large concrete program expression. -/
theorem valid_delivers (state : Global G (ControlLoop.Memory (NodeAttempt.State V k bits)))
    (hv : ControlInvariant.Valid G source (Invariant G source payload) (Ready G payload) state)
    (hh : (state source).halted = true) :
    ∀ v packet, (state v).core.known packet = some (payload packet) := hv.2.2 hh

section Canonical

variable (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
local notation "data" => GraphData.data G hG source k hk hn
variable (a bfs exponent : ℕ) (ids : V ↪ ℕ) (hid : ∀ v, ids v ≤ (Fintype.card V)^exponent)

/-- Every actual outer-loop body preserves the input/payload invariant,
reports one common success flag, and success means all payloads arrived. -/
theorem body_contract (j : ℕ) :
    ControlInvariant.BodyContract G source (Invariant G source payload) (Ready G payload)
      (NodeProtocol.body data a bits exponent ids hid j) NodeAttempt.success := by
  unfold NodeProtocol.body
  split_ifs with hj
  · exact regular_contract G source payload hG a ((data).trials (NodeProtocol.guess data j))
      ((data).horizon (NodeProtocol.guess data j)) (data).R (NodeProtocol.guess data j)
      (NodeEncoding.tokenBits (data).n exponent) (NodeEncoding.tagBits (data).n exponent)
      hn ((data).trials_pos (NodeProtocol.initial_le_guess data j))
      ((data).trials_le_vertices (NodeProtocol.initial_le_guess data j))
      ((data).horizon_pos (NodeProtocol.initial_le_guess data j))
      (GraphData.context G hG source k hk hn).neighbors
      (GraphData.dist_le_radius G source) ids _ _
      ((data).packets_le_trials_mul_guess (NodeProtocol.initial_le_guess data j))
  · exact fallback_contract G source payload hG (data).R (GraphData.dist_le_radius G source)

theorem last_success (state : Global G (NodeAttempt.State V k bits))
    (choices : (NodeProtocol.body data a bits exponent ids hid (NodeProtocol.last data)).Choices) :
    NodeAttempt.success (view G source)
      ((NodeProtocol.body data a bits exponent ids hid (NodeProtocol.last data)).eval G state choices source) = true := by
  have he : NodeProtocol.body data a bits exponent ids hid (NodeProtocol.last data) =
      NodeAttempt.fallback k bits (data).R := by
    unfold NodeProtocol.body
    split_ifs with h
    · exact False.elim ((Nat.lt_irrefl _) h)
    · rfl
  revert choices
  rw [he]
  intro choices
  exact fallback_success G source (data).R state choices

/-- Every positive finite prefix preserves the synchronized halt flags
and the full core invariant needed by the next conditional failure bound. -/
theorem prefix_valid (count : ℕ)
    (choices : (ControlLoop.loop (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
      (NodeProtocol.charge data a bfs) count).Choices)
    (hpositive : 0 < ((ControlLoop.loop (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
      (NodeProtocol.charge data a bfs) count).law G (initial G data bfs bits source payload)).weight choices) :
    ControlInvariant.Valid G source (Invariant G source payload) (Ready G payload)
      ((ControlLoop.loop (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
        (NodeProtocol.charge data a bfs) count).eval G (initial G data bfs bits source payload) choices) :=
  ControlInvariant.loop_preserves G source (Invariant G source payload) (Ready G payload)
    (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success (NodeProtocol.charge data a bfs)
    count (fun j _ => body_contract G source payload hG hk hn a exponent ids hid j)
    (initial G data bfs bits source payload) (initial_valid G data bfs bits source payload) choices hpositive

/-- Actual completion is certain for every positive complete execution:
the final fallback reports success even if every randomized attempt failed. -/
theorem program_valid
    (choices : (NodeProtocol.program data a bfs bits exponent ids hid).Choices)
    (hpositive : 0 < ((NodeProtocol.program data a bfs bits exponent ids hid).law G
      (initial G data bfs bits source payload)).weight choices) :
    ControlInvariant.Valid G source (Invariant G source payload) (Ready G payload)
      ((NodeProtocol.program data a bfs bits exponent ids hid).eval G
        (initial G data bfs bits source payload) choices) :=
  ControlInvariant.loop_preserves G source (Invariant G source payload) (Ready G payload)
    (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success (NodeProtocol.charge data a bfs)
    (NodeProtocol.last data+1) (fun j _ => body_contract G source payload hG hk hn a exponent ids hid j)
    (initial G data bfs bits source payload) (initial_valid G data bfs bits source payload) choices hpositive

theorem program_halted
    (choices : (NodeProtocol.program data a bfs bits exponent ids hid).Choices)
    (hpositive : 0 < ((NodeProtocol.program data a bfs bits exponent ids hid).law G
      (initial G data bfs bits source payload)).weight choices) :
    (((NodeProtocol.program data a bfs bits exponent ids hid).eval G
      (initial G data bfs bits source payload) choices) source).halted = true :=
  ControlInvariant.loop_final_halted G source (Invariant G source payload) (Ready G payload)
    (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success (NodeProtocol.charge data a bfs)
    (NodeProtocol.last data) (fun j _ => body_contract G source payload hG hk hn a exponent ids hid j)
    (fun state _ choices _ => last_success G source hG hk hn a exponent ids hid state choices)
    (initial G data bfs bits source payload) (initial_valid G data bfs bits source payload) choices hpositive

theorem program_delivers
    (choices : (NodeProtocol.program data a bfs bits exponent ids hid).Choices)
    (hpositive : 0 < ((NodeProtocol.program data a bfs bits exponent ids hid).law G
      (initial G data bfs bits source payload)).weight choices) :
    ∀ v packet, (((NodeProtocol.program data a bfs bits exponent ids hid).eval G
      (initial G data bfs bits source payload) choices) v).core.known packet = some (payload packet) := by
  exact valid_delivers G source payload _
    (program_valid G source payload hG hk hn a bfs exponent ids hid choices hpositive)
    (program_halted G source payload hG hk hn a bfs exponent ids hid choices hpositive)

/-- A physically realized completion prefix of the same local program.
Its transcript is a prefix of the full transcript and its length is exactly
the elapsed counter, after the already completed BFS setup cost. -/
theorem physical_completion
    (choices : (NodeProtocol.program data a bfs bits exponent ids hid).Choices)
    (hpositive : 0 < ((NodeProtocol.program data a bfs bits exponent ids hid).law G
      (initial G data bfs bits source payload)).weight choices) :
    ∃ (stop : ℕ) (hstop : stop ≤ NodeProtocol.last data+1) (suffix : List (RoundTranscript G)),
      (∀ v packet,
        (CompletionTimeline.boundary (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
          (NodeProtocol.charge data a bfs) G (initial G data bfs bits source payload)
          (NodeProtocol.last data+1) choices stop hstop v).core.known packet = some (payload packet)) ∧
      (NodeProtocol.program data a bfs bits exponent ids hid).eval G
        (initial G data bfs bits source payload) choices =
        CompletionTimeline.boundary (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
          (NodeProtocol.charge data a bfs) G (initial G data bfs bits source payload)
          (NodeProtocol.last data+1) choices stop hstop ∧
      (NodeProtocol.program data a bfs bits exponent ids hid).transcript G
        (initial G data bfs bits source payload) choices =
        (ControlLoop.loop (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
          (NodeProtocol.charge data a bfs) stop).transcript G (initial G data bfs bits source payload)
          (CompletionTimeline.prefixChoices (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
            (NodeProtocol.charge data a bfs) (NodeProtocol.last data+1) choices stop hstop) ++ suffix ∧
      (((NodeProtocol.program data a bfs bits exponent ids hid).eval G
        (initial G data bfs bits source payload) choices) source).elapsed =
        bfs*(data).R +
          ((ControlLoop.loop (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
            (NodeProtocol.charge data a bfs) stop).transcript G (initial G data bfs bits source payload)
            (CompletionTimeline.prefixChoices (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success
              (NodeProtocol.charge data a bfs) (NodeProtocol.last data+1) choices stop hstop)).length := by
  exact ControlInvariant.physical_completion G source (Invariant G source payload) (ReadyAt G payload)
    (NodeProtocol.body data a bits exponent ids hid) NodeAttempt.success (NodeProtocol.charge data a bfs)
    (NodeProtocol.last data) (fun j _ => body_contract G source payload hG hk hn a exponent ids hid j)
    (fun state _ choices _ => last_success G source hG hk hn a exponent ids hid state choices)
    (fun j _ => NodeProtocol.body_round_bound data a bfs bits exponent ids hid j)
    (initial G data bfs bits source payload) (initial_valid G data bfs bits source payload) choices hpositive

end Canonical

end
end Congest.NodeProtocolCorrect
