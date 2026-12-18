import Congest.Asymptotics
import Congest.ReferenceReduction
import Congest.Benchmark
import Congest.SelectedDelivery

/-!
# The checked quantitative conclusion of Theorem 1.1

`PriorFacts` is the modular interface for the graph facts and the existence
of deterministic broadcast. `ClosedTheorem.provedPriorFacts` constructs
every field from proved results. The comparison constant is explicit and
uniform across graphs. All optimizer, sampling, hierarchy, and doubling
bounds are proved here; none is a field of this interface.

The universal local program realizing the recorded-history law is a separate
construction. This file does not identify a graph-indexed mathematical law
with a distributed algorithm by definition.
-/

namespace Congest.MainAnalysis

noncomputable section
universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Modular graph certificates for fixed bandwidths. These correspond to
the source-path, terminal-packing, and cut facts in Appendix B and its cited
proofs. The closed theorem supplies all fields using `TemporalCuts`,
`ShortSourcePaths`, `TerminalPacking`, and `ConcreteBenchmark`. -/
structure PriorFacts (source : V) (k payloadBits linkBits : ℕ) (comparison : ℝ) where
  tau : ℕ
  tau_pos : 0 < tau
  source_paths : ReferenceReduction.SourcePaths G source k tau
  terminal_packing : ReferenceReduction.TerminalPacking G source k tau
  deterministic_exists : ∃ horizon, Benchmark.Admissible G source k payloadBits linkBits horizon
  cut_lower_bound : ∀ horizon, Benchmark.Admissible G source k payloadBits linkBits horizon →
    (tau:ℝ) ≤ comparison*(horizon:ℝ)

theorem benchmark_bound (source : V) (k payloadBits linkBits : ℕ) (comparison : ℝ)
    (prior : PriorFacts G source k payloadBits linkBits comparison) :
    (prior.tau:ℝ) ≤ comparison*(Benchmark.OPT G source k payloadBits linkBits:ℝ) :=
  Benchmark.lower_bound G source k payloadBits linkBits prior.tau comparison
    prior.deterministic_exists prior.cut_lower_bound

theorem worst_case (hG : G.Connected) (source : V) (k : ℕ) (hk : 0 < k)
    (hn : 2 ≤ Fintype.card V) (a bfs : ℕ)
    (ω : (GraphData.context G hG source k hk hn).Outcome a) :
    ((GraphData.context G hG source k hk hn).rounds a bfs ω:ℝ) ≤
      Asymptotics.roundConstant a bfs*((G.diam:ℝ)+k)*(Real.log (Fintype.card V:ℝ))^3 := by
  apply Asymptotics.worst_case_diameter
    (GraphData.context G hG source k hk hn) a bfs G.diam
  exact GraphData.radius_le_diameter G hG source

theorem high_probability (hG : G.Connected) (source : V) (k payloadBits linkBits : ℕ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
    (comparison : ℝ) (hcomparison : 0 ≤ comparison)
    (prior : PriorFacts G source k payloadBits linkBits comparison)
    (a bfs : ℕ) (α : ℝ) (hα : α ≤ (a:ℝ)+1) :
    ((GraphData.context G hG source k hk hn).law a).expect (fun ω => if
      (Asymptotics.roundConstant a bfs*comparison)*
        (Benchmark.OPT G source k payloadBits linkBits:ℝ)*(Real.log (Fintype.card V:ℝ))^3 <
        ((GraphData.context G hG source k hk hn).rounds a bfs ω:ℝ) then 1 else 0) ≤
      (Fintype.card V:ℝ)^(-α) := by
  apply Asymptotics.optimal_runtime_tail (GraphData.context G hG source k hk hn)
    a bfs prior.tau (Benchmark.OPT G source k payloadBits linkBits)
    (ReferenceReduction.source_paths_initial_bound G hG source k prior.tau hk prior.tau_pos hn
      prior.source_paths)
    (ReferenceReduction.terminal_packing_above G hG source k prior.tau hk prior.tau_pos hn
      prior.terminal_packing)
    comparison hcomparison (benchmark_bound G source k payloadBits linkBits comparison prior) α hα

/-- The chosen integer accuracy parameter is independent of the network,
source and packet values. Both runtime constants are therefore uniform. -/
theorem uniform_parameter (α : ℝ) (bfs : ℕ) (comparison : ℝ) (hcomparison : 0 ≤ comparison) :
    ∃ a : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
      (source : V) (k payloadBits linkBits : ℕ) (hk : 0 < k)
      (hn : 2 ≤ Fintype.card V)
      (prior : PriorFacts G source k payloadBits linkBits comparison),
      (∀ ω : (GraphData.context G hG source k hk hn).Outcome a,
        ((GraphData.context G hG source k hk hn).rounds a bfs ω:ℝ) ≤
          Asymptotics.roundConstant a bfs*((G.diam:ℝ)+k)*(Real.log (Fintype.card V:ℝ))^3) ∧
      (((GraphData.context G hG source k hk hn).law a).expect (fun ω => if
        (Asymptotics.roundConstant a bfs*comparison)*
          (Benchmark.OPT G source k payloadBits linkBits:ℝ)*(Real.log (Fintype.card V:ℝ))^3 <
          ((GraphData.context G hG source k hk hn).rounds a bfs ω:ℝ) then 1 else 0) ≤
        (Fintype.card V:ℝ)^(-α)) := by
  obtain ⟨a,ha⟩ := Asymptotics.failure_parameter_exists α
  refine ⟨a,?_⟩
  intro V _ _ G _ hG source k payloadBits linkBits hk hn prior
  exact ⟨worst_case G hG source k hk hn a bfs,
    high_probability G hG source k payloadBits linkBits hk hn comparison hcomparison prior a bfs α ha⟩

end
end Congest.MainAnalysis
