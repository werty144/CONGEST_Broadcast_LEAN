import Congest.UniformTheorem
import Congest.ConcreteBFSCorrect
import Congest.ConcreteBenchmark
import Congest.ShortSourcePathsTau
import Congest.TerminalPacking

/-!
# Theorem 1.1 with all graph and startup facts proved

This is the public theorem for the foundational development. Its only
premises describe the input graph, identifier and packet size bounds.
There is no caller-supplied path-packing, coding, or BFS theorem.
-/

namespace Congest.ClosedTheorem

open Bootstrap NetworkProgram
noncomputable section
universe u

def linkCoefficient (idExponent packetExponent payloadExponent : ℕ) : ℕ :=
  max (1024*(1+idExponent+packetExponent))
    (118+idExponent+packetExponent+payloadExponent)

def comparison (idExponent packetExponent payloadExponent lowerFactor : ℕ) : ℝ :=
  (linkCoefficient idExponent packetExponent payloadExponent*lowerFactor+1 : ℕ)

theorem linkCoefficient_eq (idExponent packetExponent payloadExponent : ℕ) :
    linkCoefficient idExponent packetExponent payloadExponent =
      UniformTheorem.linkCoefficient
        (ConcreteBFS.reference.{u} idExponent packetExponent) payloadExponent := rfl

section Graph

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every field of the old reference interface is now a proved theorem. -/
def provedPriorFacts (hG : G.Connected) (source : V) (k bits : ℕ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
    (packetExponent payloadExponent lowerFactor coefficient : ℕ)
    (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (hlower : Nat.clog 2 (Fintype.card V) ≤ lowerFactor*bits)
    (hupper : bits ≤ payloadExponent*Nat.clog 2 (Fintype.card V))
    (hcoefficient : packetExponent+payloadExponent ≤ coefficient) :
    MainAnalysis.PriorFacts G source k bits
      (coefficient*Nat.clog 2 (Fintype.card V)) (coefficient*lowerFactor+1 : ℕ) where
  tau := TemporalCuts.tau G source k
  tau_pos := TemporalCuts.tau_pos G hG source k hk hn
  source_paths := ShortSourcePaths.sourcePaths_at_tau G hG source k hk hn
  terminal_packing := TerminalPacking.terminalPacking_of_sourcePaths G source k
    (TemporalCuts.tau G source k) (TemporalCuts.tau_pos G hG source k hk hn)
    (ShortSourcePaths.sourcePaths_at_tau G hG source k hk hn)
  deterministic_exists := ConcreteBenchmark.deterministic_exists G hG source k bits
    packetExponent payloadExponent coefficient hpackets hupper hcoefficient
  cut_lower_bound := ConcreteBenchmark.cut_lower_bound G source k bits coefficient lowerFactor
    hn hlower

end Graph

/-- One actual port-local algorithm, chosen before the graph and payload,
with zero-round singleton delivery, bounded messages, unconditional delivery,
the diameter bound, and the competitive high-probability bound. -/
theorem theorem_1_1 (α : ℝ)
    (idExponent packetExponent payloadExponent lowerFactor : ℕ) :
    ∃ program : UniformProgram.{u} idExponent packetExponent,
      program.reference = ConcreteBFS.reference idExponent packetExponent ∧
      (∀ (V : Type u) [Fintype V] [LinearOrder V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (source : V) (k bits : ℕ)
        (ids : V ↪ ℕ) (payload : Fin k → Packet bits), Fintype.card V = 1 →
        ∀ v, program.startOrReturn ids (rawView G v) (inputAt source payload v) =
          Sum.inl (some (List.ofFn payload))) ∧
      (∀ (V : Type u) [Fintype V] [LinearOrder V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
        (source : V) (k bits : ℕ) (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
        (ids : V ↪ ℕ) (hid : ∀ v, ids v ≤ (Fintype.card V)^idExponent)
        (payload : Fin k → Packet bits)
        (hpackets : k ≤ (Fintype.card V)^packetExponent)
        (hlower : Nat.clog 2 (Fintype.card V) ≤ lowerFactor*bits)
        (hupper : bits ≤ payloadExponent*Nat.clog 2 (Fintype.card V)),
        UniformTheorem.Guarantees G hG program source k bits hk hn ids hid payload
          payloadExponent lowerFactor (linkCoefficient idExponent packetExponent payloadExponent)
          α (comparison idExponent packetExponent payloadExponent lowerFactor)
          (Benchmark.OPT G source k bits
            (linkCoefficient idExponent packetExponent payloadExponent*
              Nat.clog 2 (Fintype.card V)))) := by
  obtain ⟨program,href,hsingle,hmain⟩ := UniformTheorem.theorem_1_1.{u} α
    idExponent packetExponent payloadExponent lowerFactor
    (comparison idExponent packetExponent payloadExponent lowerFactor)
    (ConcreteBFS.reference idExponent packetExponent)
  refine ⟨program,href,hsingle,?_⟩
  intro V _ _ G _ hG source k bits hk hn ids hid payload hpackets hlower hupper
  have hcoefficient : packetExponent+payloadExponent ≤
      linkCoefficient idExponent packetExponent payloadExponent := by
    have h := le_max_right (1024*(1+idExponent+packetExponent))
      (118+idExponent+packetExponent+payloadExponent)
    dsimp only [linkCoefficient]
    omega
  exact hmain V G hG source k bits hk hn ids hid payload hpackets hlower hupper
    (provedPriorFacts G hG source k bits hk hn packetExponent payloadExponent lowerFactor
      (linkCoefficient idExponent packetExponent payloadExponent)
      hpackets hlower hupper hcoefficient)

end
end Congest.ClosedTheorem
