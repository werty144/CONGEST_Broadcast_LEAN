import Congest.NetworkProgram
import Mathlib.Data.Nat.Lattice

/-!
# A deterministic minimax broadcast benchmark

The competitor may choose a graph-specific program and arbitrary local
memory. Messages may be arbitrary encoded functions of that memory, so
network coding is allowed. Correctness is required for every possible
payload vector; only the source is initialized with that vector. A fixed
link alphabet is explicit, avoiding an infimum over unspecified constants
hidden in the phrase O(log n).
-/

namespace Congest.Benchmark

open NetworkProgram
universe u

def Deterministic {Id : Type u} {S T : View Id → Type u} : Program Id S T → Prop
  | .local _ => True
  | .exchange _ _ _ _ => True
  | .draw _ _ _ => False
  | .seq first second => Deterministic first ∧ Deterministic second

theorem deterministic_choices {Id : Type u} {S T : View Id → Type u}
    (code : Program Id S T) (h : Deterministic code) : Nonempty code.Choices := by
  induction code with
  | «local» update => exact ⟨PUnit.unit⟩
  | exchange Message bits encode round => exact ⟨PUnit.unit⟩
  | draw Coin finite random => exact False.elim h
  | seq first second ihfirst ihsecond =>
      obtain ⟨a⟩ := ihfirst h.1
      obtain ⟨b⟩ := ihsecond h.2
      exact ⟨⟨a,b⟩⟩

variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

def initialState {S : View Id → Type u} {k payloadBits : ℕ}
    (source : Id) (init : ∀ view, Option (Fin k → Fin (2^payloadBits)) → S view)
    (payload : Fin k → Fin (2^payloadBits)) : Program.Global G S :=
  fun v => init (Program.view G v) (if v = source then some payload else none)

def Admissible (source : Id) (k payloadBits linkBits horizon : ℕ) : Prop :=
  ∃ (S T : View Id → Type u)
    (init : ∀ view, Option (Fin k → Fin (2^payloadBits)) → S view)
    (decode : ∀ view, T view → Fin k → Option (Fin (2^payloadBits)))
    (code : Program Id S T),
    Deterministic code ∧ code.rounds ≤ horizon ∧ code.maxBits ≤ linkBits ∧
    ∀ payload choices v packet,
      decode (Program.view G v) (code.eval G (initialState G source init payload) choices v) packet =
        some (payload packet)

noncomputable def OPT (source : Id) (k payloadBits linkBits : ℕ) : ℕ :=
  sInf {horizon | Admissible G source k payloadBits linkBits horizon}

theorem optimal_admissible (source : Id) (k payloadBits linkBits : ℕ)
    (hexists : ∃ horizon, Admissible G source k payloadBits linkBits horizon) :
    Admissible G source k payloadBits linkBits (OPT G source k payloadBits linkBits) :=
  Nat.sInf_mem hexists

theorem optimal_le (source : Id) (k payloadBits linkBits horizon : ℕ)
    (h : Admissible G source k payloadBits linkBits horizon) :
    OPT G source k payloadBits linkBits ≤ horizon := Nat.sInf_le h

/-- A cited lower bound proved for every deterministic protocol is inherited
by the actual minimum, rather than assumed for an unconstrained number named
OPT. Existence is supplied by a standard deterministic BFS broadcast. -/
theorem lower_bound (source : Id) (k payloadBits linkBits tau : ℕ) (constant : ℝ)
    (hexists : ∃ horizon, Admissible G source k payloadBits linkBits horizon)
    (hlower : ∀ horizon, Admissible G source k payloadBits linkBits horizon →
      (tau:ℝ) ≤ constant*(horizon:ℝ)) :
    (tau:ℝ) ≤ constant*(OPT G source k payloadBits linkBits:ℝ) :=
  hlower _ (optimal_admissible G source k payloadBits linkBits hexists)

end Congest.Benchmark
