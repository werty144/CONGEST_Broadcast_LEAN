import Congest.NodeAttemptProbability
import Congest.NodeProtocolCorrect
import Congest.NodeProtocolRuntime
import Congest.MainAnalysis

/-! The optimal high-probability bound for the actual local protocol,
including the state-dependent repeated attempts and its stopping rule. -/

namespace Congest.MainProbability

open NetworkProgram NetworkProgram.Program Sampling NodeProtocolRuntime
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [graphDecidable : DecidableRel G.Adj]
variable (hG : G.Connected) (source : V) (k bits : ℕ) (hk : 0 < k)
  (hn : 2 ≤ Fintype.card V)
local notation "data" => GraphData.data G hG source k hk hn
local notation "C" => GraphData.context G hG source k hk hn
local instance contextDecidable : DecidableRel (C).graph.Adj := graphDecidable
variable (a bfs exponent : ℕ) (ids : V ↪ ℕ) (hid : ∀ v, ids v ≤ (Fintype.card V)^exponent)
variable (payload : Fin k → NodePayload.Value bits)

/-- Every sufficiently large actual attempt satisfies the conditional
failure bound at every positive preceding execution, with fresh local
randomness and the actual retained local state. -/
theorem good_attempts (tau : ℕ) (hpacking : (C).PackingAbove tau) :
    GoodAttempts C a bfs bits exponent ids hid tau
      (NodeProtocolCorrect.initial G data bfs bits source payload) := by
  letI : LocalSlots.Labeling V := ⟨ids⟩
  intro j hj htau choices hp
  have hv := NodeProtocolCorrect.prefix_valid G source payload hG hk hn a bfs exponent ids hid j choices hp
  refine ⟨hv.1,fun _ => ?_⟩
  unfold NodeProtocol.body
  rw [if_pos hj]
  apply NodeAttemptProbability.attempt_failure G hG source a
    ((data).trials (NodeProtocol.guess data j)) ((data).horizon (NodeProtocol.guess data j))
    (data).R (NodeProtocol.guess data j)
    (NodeEncoding.tokenBits (data).n exponent) (NodeEncoding.tagBits (data).n exponent)
    hn ((data).trials_pos (NodeProtocol.initial_le_guess data j))
    ((data).trials_le_vertices (NodeProtocol.initial_le_guess data j))
    ((data).horizon_pos (NodeProtocol.initial_le_guess data j)) (C).neighbors
    (GraphData.dist_le_radius G source)
  · exact hpacking j htau
  · exact hv.2.1.source_eq

/-- The implemented program's actual elapsed-round counter exceeds
`O(tau log^3 n)` with probability at most `n^(-(a+1))`. -/
theorem runtime_tail (tau : ℕ) (htau : (data).initial ≤ tau) (hpacking : (C).PackingAbove tau) :
    (NodeProtocol.program data a bfs bits exponent ids hid).expect G
      (NodeProtocolCorrect.initial G data bfs bits source payload)
      (fun result => if 4*NodeProtocol.budget data a bfs*tau < (result source).elapsed then 1 else 0) ≤
      (Fintype.card V:ℝ)^(-((a:ℝ)+1)) :=
  NodeProtocolRuntime.runtime_tail C a bfs bits exponent ids hid tau htau
    (NodeProtocolCorrect.initial G data bfs bits source payload) (by rfl)
    (good_attempts G hG source k bits hk hn a bfs exponent ids hid payload tau hpacking)

/-- The precise high-probability claim for the real distributed program,
assuming only the independently stated related-work graph/OPT contracts.
All phase, local-message, state-evolution and stopping-law obligations have
been discharged by the actual-program proofs. -/
theorem high_probability (linkBits : ℕ) (comparison : ℝ)
    (prior : MainAnalysis.PriorFacts G source k bits linkBits comparison)
    (α : ℝ) (hα : α ≤ (a:ℝ)+1) :
    (NodeProtocol.program data a bfs bits exponent ids hid).expect G
      (NodeProtocolCorrect.initial G data bfs bits source payload) (fun result => if
        (Asymptotics.roundConstant a bfs*comparison)*
          (Benchmark.OPT G source k bits linkBits:ℝ)*(Real.log (Fintype.card V:ℝ))^3 <
          ((result source).elapsed:ℝ) then 1 else 0) ≤ (Fintype.card V:ℝ)^(-α) := by
  have hinit := ReferenceReduction.source_paths_initial_bound G hG source k prior.tau hk prior.tau_pos hn
    prior.source_paths
  have hpacking := ReferenceReduction.terminal_packing_above G hG source k prior.tau hk prior.tau_pos hn
    prior.terminal_packing
  exact NodeProtocolRuntime.optimal_tail C a bfs bits exponent ids hid prior.tau
    (Benchmark.OPT G source k bits linkBits) hinit comparison
    (MainAnalysis.benchmark_bound G source k bits linkBits comparison prior) α hα
    (NodeProtocolCorrect.initial G data bfs bits source payload) (by rfl)
    (good_attempts G hG source k bits hk hn a bfs exponent ids hid payload prior.tau hpacking)

end
end Congest.MainProbability
