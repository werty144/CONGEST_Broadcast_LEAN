import Congest.CodingCut
import Congest.Counters
import Congest.NodeFallback

/-! Attainment of the benchmark and its temporal-cut lower bound, both
proved for the fixed link alphabet used by the broadcast protocol. -/

namespace Congest.ConcreteBenchmark

noncomputable section
universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem deterministic_exists (hG : G.Connected) (source : V)
    (k bits packetExponent payloadExponent coefficient : ℕ)
    (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (hupper : bits ≤ payloadExponent*Nat.clog 2 (Fintype.card V))
    (hcoefficient : packetExponent+payloadExponent ≤ coefficient) :
    ∃ H, Benchmark.Admissible G source k bits
      (coefficient*Nat.clog 2 (Fintype.card V)) H := by
  refine ⟨GraphData.radius G source+k,?_⟩
  apply NodeFallback.admissible G source k bits hG (GraphData.radius G source)
    (coefficient*Nat.clog 2 (Fintype.card V)) (GraphData.dist_le_radius G source)
  exact (Counters.payload_message_bits hpackets hupper).trans
    (Nat.mul_le_mul_right _ hcoefficient)

theorem cut_lower_bound (source : V) (k bits coefficient lowerFactor : ℕ)
    (hn : 2 ≤ Fintype.card V)
    (hlower : Nat.clog 2 (Fintype.card V) ≤ lowerFactor*bits)
    (H : ℕ) (hadmissible : Benchmark.Admissible G source k bits
      (coefficient*Nat.clog 2 (Fintype.card V)) H) :
    (TemporalCuts.tau G source k : ℝ) ≤
      (coefficient*lowerFactor+1 : ℕ)*(H : ℝ) := by
  have hpositive : 0 < bits := by
    have hlog := Nat.clog_pos (by decide : 1 < 2) hn
    by_contra h
    have hz : bits=0 := by omega
    simp only [hz,Nat.mul_zero] at hlower
    omega
  exact_mod_cast CodingCut.tau_le_fixed_width G source k bits coefficient lowerFactor
    (Nat.clog 2 (Fintype.card V)) H hlower hpositive hadmissible

end
end Congest.ConcreteBenchmark
