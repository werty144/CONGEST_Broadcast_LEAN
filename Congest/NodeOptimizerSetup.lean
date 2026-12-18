import Congest.NodeOptimizerRefinement

/-!
# Optimizer initialization from locally available colors

The seed has only the common integers and the vertex's own two color bits.
One actual one-bit neighbor exchange learns the neighbor colors needed by
the fixed local dual recipe. No global graph data is placed in node memory.
-/

namespace Congest.NodeOptimizerSetup

open NodeOptimizer NodeOptimizerRefinement
open NetworkMatrix ComputableGraph ComputableSteps ComputableProtocol

universe u

structure Seed (n : ℕ) where
  r : ℕ
  H : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  r_le_n : r ≤ n
  blue : Bool
  red : Bool

def Seed.context {n : ℕ} (seed : Seed n) (Port : Type u) : Context n Port where
  r := seed.r
  H := seed.H
  n_pos := seed.n_pos
  r_pos := seed.r_pos
  r_le_n := seed.r_le_n
  blue := seed.blue
  red := seed.red
  neighborBlue := fun _ => false

def Seed.frame {n : ℕ} (seed : Seed n) (Port : Type u) : Frame n Port :=
  initialFrame (seed.context Port)

def colorRound (Id : Type u) (n : ℕ) :
    NetworkProgram.LocalRound (NodeState Id n) (NodeState Id n) (ULift.{u} Bool) where
  send _ frame _ := some ⟨frame.context.blue⟩
  update _ frame inbox :=
    { frame with context := { frame.context with
        neighborBlue := fun p => ((inbox p).map ULift.down).getD false } }

def program (Id : Type u) (n H : ℕ) :
    NetworkProgram.Program Id (NodeState Id n) (NodeState Id n) :=
  .seq
    (.exchange (ULift.{u} Bool) 1
      (Equiv.ulift.toEmbedding.trans finTwoEquiv.symm.toEmbedding) (colorRound Id n))
    (optimizerProgram Id n H)

theorem program_rounds (Id : Type u) [Fintype Id] [DecidableEq Id] (n H : ℕ) :
    (program Id n H).rounds = 1 + 4 * Parameters.iterations n H * Parameters.alternations n := by
  simp only [program, NetworkProgram.Program.rounds, optimizerProgram_rounds]

theorem program_round_bound (Id : Type u) [Fintype Id] [DecidableEq Id]
    {n H : ℕ} (hn : 2 ≤ n) (hH : 0 < H) :
    (program Id n H).rounds ≤ Parameters.optimizerRounds n H := by
  rw [program_rounds]
  have ht := Parameters.iterations_pos hn hH
  unfold Parameters.optimizerRounds
  nlinarith

theorem program_bit_bound (Id : Type u) [Fintype Id] [DecidableEq Id] (n H : ℕ) :
    (program Id n H).maxBits ≤ 3 * Wire.xBits n := by
  change max 1 (optimizerProgram Id n H).maxBits ≤ _
  refine max_le ?_ (optimizerProgram_bit_bound Id n H)
  unfold Wire.xBits Wire.polynomialBits
  omega

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]
variable (P : NetProblem G red blue) (r H : ℕ) (hr : 0 < r) (hrn : r ≤ P.n)

/-- This proof-side map supplies only own colors and common parameters. -/
def seedFrom (v : V) : Seed P.n where
  r := r
  H := H
  n_pos := P.n_pos
  r_pos := hr
  r_le_n := hrn
  blue := decide (v ∈ blue)
  red := decide (v ∈ red)

def initial : NetworkProgram.Program.Global G (NodeState V P.n) :=
  fun v => (seedFrom G red blue P r H hr hrn v).frame _

theorem colorRound_eval :
    NetworkProgram.Program.roundEval G (colorRound V P.n) (initial G red blue P r H hr hrn) =
      fun v => initialFrame (contextFrom G red blue P r H hr hrn v) := by
  rfl

/-- Exact optimizer output under the typed local-network interpreter, with
only own colors in the initial input. -/
theorem program_output
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (choices : (program V P.n H).Choices) :
    outputAt G red blue P
      (NetworkProgram.Program.eval G (program V P.n H)
        (initial G red blue P r H hr hrn) choices)
      (Parameters.iterations P.n H) = ComputableSteps.optimize P H := by
  simp only [program, NetworkProgram.Program.eval_seq, NetworkProgram.Program.eval_exchange]
  rw [colorRound_eval]
  exact optimizer_output G red blue P r H hr hrn hA hU hc hd choices.2

/-- Complete leaf certificate: exact local computation, an actual transcript
within the optimizer budget, and at most 111 log₂(n) bits per edge message. -/
theorem implemented
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (hc : P.c = costQ G red blue H) (hd : Disjoint red blue) (hH : 0 < H)
    (choices : (program V P.n H).Choices) :
    outputAt G red blue P
        ((program V P.n H).eval G (initial G red blue P r H hr hrn) choices)
        (Parameters.iterations P.n H) = ComputableSteps.optimize P H ∧
      ((program V P.n H).transcript G (initial G red blue P r H hr hrn) choices).length ≤
        Parameters.optimizerRounds P.n H ∧
      ∀ message ∈ (program V P.n H).transcript G (initial G red blue P r H hr hrn) choices,
        message.1 ≤ 111 * Nat.clog 2 P.n := by
  refine ⟨program_output G red blue P r H hr hrn hA hU hc hd choices, ?_, ?_⟩
  · rw [NetworkProgram.Program.transcript_length]
    exact program_round_bound V P.large hH
  · intro message hmem
    have hm := NetworkProgram.Program.transcript_bits G (program V P.n H)
      (initial G red blue P r H hr hrn) choices message hmem
    have hx := Wire.x_bits_le P.large
    have hp := program_bit_bound V P.n H
    omega

end Congest.NodeOptimizerSetup
