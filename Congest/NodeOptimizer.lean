import Congest.UniformProtocol
import Congest.ProtocolEncoding
import Congest.NetworkProgram

/-!
# Optimizer as uniform node-memory programs

The context consists only of common phase parameters, own colors, and
neighbor colors. Memory stores owned arc indices, an optional-use injection
index, and own potential indices. The two LocalRound implementations have
no graph parameter and run the previously proved rational message recipes.
-/

namespace Congest.NodeOptimizer

open Finset
open ComputableProtocol UniformProtocol

universe u

@[ext] structure Context (n : ℕ) (Port : Type u) where
  r : ℕ
  H : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  r_le_n : r ≤ n
  blue : Bool
  red : Bool
  neighborBlue : Port → Bool

@[ext] structure Frame (n : ℕ) (Port : Type u) where
  context : Context n Port
  baseX : Port → XI n
  queryX : Port → XI n
  currentX : Port → XI n
  baseInjection : XI n
  queryInjection : XI n
  currentInjection : XI n
  baseY : YI n
  queryY : YI n
  currentY : YI n
  sumX : Port → ℚ
  sumInjection : ℚ

def optionTriple {T : Type*} : Option (Triple T) → Triple (Option T)
  | none => (none, none, none)
  | some t => (some t.1, some t.2.1, some t.2.2)

abbrev IncomingPort {n : ℕ} {Port : Type u} (C : Context n Port) :=
  {p : Port // C.neighborBlue p = false}

def sendDual {n : ℕ} {Port : Type u} (f : Frame n Port) : Option (Triple (YI n)) :=
  if f.context.blue then none else some (f.baseY, f.queryY, f.currentY)

def sendPrimal {n : ℕ} {Port : Type u} (f : Frame n Port) (p : Port) : Option (Triple (XI n)) :=
  if f.context.blue then none else some (f.baseX p, f.queryX p, f.currentX p)

theorem arc_capacity {n : ℕ} {Port : Type u} (C : Context n Port) : (4 : ℚ) ≤ 4 * n := by
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast C.n_pos
  linarith

theorem injection_capacity {n : ℕ} {Port : Type u} (C : Context n Port) :
    (1 : ℚ) ≤ C.r ∧ (C.r : ℚ) ≤ 4 * n := by
  constructor
  · exact_mod_cast C.r_pos
  · have hr : (C.r : ℚ) ≤ n := by exact_mod_cast C.r_le_n
    have hn : (0 : ℚ) ≤ n := by positivity
    linarith

def receiveDual {n : ℕ} {Port : Type u} (f : Frame n Port)
    (inbox : Port → Option (Triple (YI n))) : Frame n Port :=
  if f.context.blue then f else
    { f with
      currentX := fun p => primalMessageRecipe n f.context.n_pos 4 (1 / (8 * (f.context.H : ℚ)))
        (by norm_num) (arc_capacity f.context) (f.baseX p)
        (optionTriple (sendDual f)) (optionTriple (inbox p))
      currentInjection := if f.context.red then
        primalMessageRecipe n f.context.n_pos (f.context.r : ℚ) (-1 / 2)
          (injection_capacity f.context).1 (injection_capacity f.context).2 f.baseInjection
          (none, none, none) (optionTriple (sendDual f))
        else f.currentInjection }

def receivePrimal {n : ℕ} {Port : Type u} [Fintype Port] (f : Frame n Port)
    (inbox : Port → Option (Triple (XI n))) : Frame n Port :=
  if f.context.blue then f else
    { f with
      currentY := dualMessageRecipe n f.context.r f.baseY
        (fun p => (f.baseX p, f.queryX p, f.currentX p))
        (fun p : IncomingPort f.context => optionTriple (inbox p.val))
        (if f.context.red then some (f.baseInjection, f.queryInjection, f.currentInjection) else none) }

def zeroPotential (n : ℕ) : YI n := ⟨262144 * n^3, by unfold Grids.ySize; omega⟩

/-- Start the first proximal call from the stored full iterate. -/
def beginOuter {n : ℕ} {Port : Type u} (f : Frame n Port) : Frame n Port :=
  { f with
    baseX := f.currentX
    queryX := f.currentX
    baseInjection := f.currentInjection
    queryInjection := f.currentInjection
    baseY := f.currentY
    queryY := f.currentY
    currentY := zeroPotential n }

/-- Save the half iterate into the local average accumulator and use it as
the second call's query. The proximal base remains the full iterate. -/
def midpoint {n : ℕ} {Port : Type u} (f : Frame n Port) : Frame n Port :=
  if f.context.blue then f else { f with
    queryX := f.currentX
    queryInjection := f.currentInjection
    queryY := f.currentY
    currentY := zeroPotential n
    sumX := fun p => f.sumX p + primalValue n 4 (f.currentX p)
    sumInjection := if f.context.red then
      f.sumInjection + primalValue n (f.context.r : ℚ) f.currentInjection else f.sumInjection }

def initialFrame {n : ℕ} {Port : Type u} (C : Context n Port) : Frame n Port where
  context := C
  baseX := fun _ => 0
  queryX := fun _ => 0
  currentX := fun _ => 0
  baseInjection := 0
  queryInjection := 0
  currentInjection := 0
  baseY := zeroPotential n
  queryY := zeroPotential n
  currentY := zeroPotential n
  sumX := fun _ => 0
  sumInjection := 0

def arcOutput {n : ℕ} {Port : Type u} (f : Frame n Port) (N : ℕ) (p : Port) : ℚ :=
  let x := f.sumX p / (N : ℚ)
  ComputableSteps.outputDelta n * (Int.floor (x / ComputableSteps.outputDelta n) : ℚ)

def injectionOutput {n : ℕ} {Port : Type u} (f : Frame n Port) (N : ℕ) : ℚ :=
  let x := f.sumInjection / (N : ℚ)
  ComputableSteps.outputDelta n * (Int.floor (x / ComputableSteps.outputDelta n) : ℚ)

abbrev NodeState (Id : Type u) (n : ℕ) (view : NetworkProgram.View Id) := Frame n (NetworkProgram.Port view)

def dualRound (Id : Type u) (n : ℕ) :
    NetworkProgram.LocalRound (NodeState Id n) (NodeState Id n) (ULift.{u} (Triple (YI n))) where
  send _ f _ := (sendDual f).map ULift.up
  update _ f inbox := receiveDual f (fun p => (inbox p).map ULift.down)

def primalRound (Id : Type u) (n : ℕ) :
    NetworkProgram.LocalRound (NodeState Id n) (NodeState Id n) (ULift.{u} (Triple (XI n))) where
  send _ f p := (sendPrimal f p).map ULift.up
  update _ f inbox := receivePrimal f (fun p => (inbox p).map ULift.down)

def alternationProgram (Id : Type u) (n : ℕ) :
    NetworkProgram.Program Id (NodeState Id n) (NodeState Id n) :=
  .seq
    (.exchange (ULift.{u} (Triple (YI n))) (3 * Wire.xBits n)
      (Equiv.ulift.toEmbedding.trans (ProtocolEncoding.dualTripleEncoding n)) (dualRound Id n))
    (.exchange (ULift.{u} (Triple (XI n))) (3 * Wire.xBits n)
      (Equiv.ulift.toEmbedding.trans (ProtocolEncoding.primalTripleEncoding n)) (primalRound Id n))

def stepProgram (Id : Type u) (n : ℕ) :
    NetworkProgram.Program Id (NodeState Id n) (NodeState Id n) :=
  (alternationProgram Id n).iterate (Parameters.alternations n)

def outerProgram (Id : Type u) (n : ℕ) :
    NetworkProgram.Program Id (NodeState Id n) (NodeState Id n) :=
  .seq (.local (fun _ f => beginOuter f))
    (.seq (stepProgram Id n) (.seq (.local (fun _ f => midpoint f)) (stepProgram Id n)))

/-- A single graph-independent source program for every node of the
optimizer, parameterized only by common learned integers n and H. -/
def optimizerProgram (Id : Type u) (n H : ℕ) :
    NetworkProgram.Program Id (NodeState Id n) (NodeState Id n) :=
  (outerProgram Id n).iterate (Parameters.iterations n H)

theorem alternationProgram_rounds (Id : Type u) (n : ℕ) :
    (alternationProgram Id n).rounds = 2 := rfl

theorem optimizerProgram_rounds (Id : Type u) [Fintype Id] [DecidableEq Id] (n H : ℕ) :
    (optimizerProgram Id n H).rounds =
      4 * Parameters.iterations n H * Parameters.alternations n := by
  simp only [optimizerProgram, NetworkProgram.Program.iterate_rounds, outerProgram,
    NetworkProgram.Program.rounds, stepProgram, alternationProgram_rounds]
  ring

theorem optimizerProgram_round_bound (Id : Type u) [Fintype Id] [DecidableEq Id] (n H : ℕ) :
    (optimizerProgram Id n H).rounds ≤ Parameters.optimizerRounds n H := by
  rw [optimizerProgram_rounds]
  unfold Parameters.optimizerRounds
  nlinarith

theorem optimizerProgram_bit_bound (Id : Type u) [Fintype Id] [DecidableEq Id] (n H : ℕ) :
    (optimizerProgram Id n H).maxBits ≤ 3 * Wire.xBits n := by
  apply (NetworkProgram.Program.iterate_bits _ _).trans
  simp only [outerProgram, NetworkProgram.Program.maxBits, Nat.zero_max, Nat.max_self]
  have h := NetworkProgram.Program.iterate_bits (alternationProgram Id n) (Parameters.alternations n)
  simpa only [stepProgram, alternationProgram, NetworkProgram.Program.maxBits, Nat.max_self] using h

end Congest.NodeOptimizer
