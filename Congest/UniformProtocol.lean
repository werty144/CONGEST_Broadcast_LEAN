import Congest.LocalRecipes

/-!
# Uniform message-driven optimizer implementation

`primalMessageRecipe` and `dualMessageRecipe` are fixed local programs. They
have no graph or matrix argument. The network assembly below supplies their
inputs from own memory and one neighbor exchange. `Problem` is retained as
an indexing/proof wrapper in the assembly; the program reads only n and an
owned coordinate's capacity and cost, never its global matrix.
-/

namespace Congest.UniformProtocol

open Finset
open NetworkMatrix ComputableGraph ComputableSteps ComputableLocality ComputableProtocol LocalRecipes

abbrev XI (n : ℕ) := Fin (RationalGrids.xCount n + 1)
abbrev YI (n : ℕ) := Fin (Grids.ySize n + 1)

def potential (n : ℕ) (i : YI n) : ℚ := RationalGrids.decode (-1) 1 (Grids.ySize n) i.val
def potentialValue (n : ℕ) (i : Option (YI n)) : ℚ := i.elim 0 (potential n)
def present {T : Type*} (x : Option T) : ℚ := if x.isSome then 1 else 0
def primalValue (n : ℕ) (U : ℚ) (i : XI n) : ℚ :=
  RationalGrids.decode (RationalGrids.nu n) U (RationalGrids.xCount n) i.val

/-- Uniform primal code: only scalar parameters, an owned index, and two
potential-message triples are inputs. -/
def primalMessageRecipe (n : ℕ) (hn : 0 < n) (U cost : ℚ)
    (hUlo : 1 ≤ U) (hUhi : U ≤ 4 * n) (base : XI n)
    (tail head : Triple (Option (YI n))) : XI n :=
  let grid := RationalGrids.grid n hn U hUlo hUhi
  primalRecipe n hn U cost (grid.decode base)
    (present tail.1 + present head.1)
    ((potentialValue n tail.1)^2 + (potentialValue n head.1)^2)
    (potentialValue n tail.2.1 - potentialValue n head.2.1)
    ((potentialValue n tail.2.2)^2 + (potentialValue n head.2.2)^2)
    hUlo hUhi (grid.decode_pos base)

/-- Uniform dual code: outgoing arcs are owned, incoming arcs are represented
by received messages, and an injection index is locally present exactly at a
red vertex. The finite types enumerate only that vertex's local neighbors. -/
def dualMessageRecipe {O I : Type*} [Fintype O] [Fintype I]
    (n r : ℕ) (baseY : YI n) (outgoing : O → Triple (XI n))
    (incoming : I → Triple (Option (XI n))) (injection : Option (Triple (XI n))) : YI n :=
  dualRecipe n (potential n baseY)
    (fun u => primalValue n 4 (outgoing u).1)
    (fun u => primalValue n 4 (outgoing u).2.1)
    (fun u => primalValue n 4 (outgoing u).2.2)
    (fun u => (incoming u).1.elim 0 (primalValue n 4))
    (fun u => (incoming u).2.1.elim 0 (primalValue n 4))
    (fun u => (incoming u).2.2.elim 0 (primalValue n 4))
    (injection.elim 0 (fun i => primalValue n (r : ℚ) i.1))
    (injection.elim 0 (fun i => primalValue n (r : ℚ) i.2.1))
    (injection.elim 0 (fun i => primalValue n (r : ℚ) i.2.2))

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]

theorem ownY_value (P : NetProblem G red blue) (y : Row blue → YIndex P) (u : V) :
    potentialValue P.n (ownY G red blue P y u) = rowValue blue (decodeY P y) u := by
  unfold ownY rowValue potentialValue
  split_ifs <;> rfl

theorem ownY_present (P : NetProblem G red blue) (y : Row blue → YIndex P) (u : V) :
    present (ownY G red blue P y u) = rowWeight blue u := by
  unfold ownY rowWeight
  split_ifs <;> rfl

def ownTriple (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) (u : V) : Triple (Option (YIndex P)) :=
  (ownY G red blue P base.y u, ownY G red blue P query.y u, ownY G red blue P current u)

/-- The first exchange is followed by the fixed graph-independent primal
recipe at the tail owner of every arc, or locally at an injection vertex. -/
def uniformStageX (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) (j : Variable G red blue) : XIndex P :=
  match j with
  | .inl e => primalMessageRecipe P.n P.n_pos (P.U (.inl e)) (P.c (.inl e))
      (P.lower (.inl e)) (P.upper (.inl e)) (base.x (.inl e))
      (ownTriple G red blue P base query current e.val.1)
      (exchange G (sendYTriple G red blue P base query current) e.val.1 ⟨e.val.2, e.property.1⟩)
  | .inr a => primalMessageRecipe P.n P.n_pos (P.U (.inr a)) (P.c (.inr a))
      (P.lower (.inr a)) (P.upper (.inr a)) (base.x (.inr a))
      (none, none, none) (ownTriple G red blue P base query current a.val)

theorem uniformStageX_correct (P : NetProblem G red blue) (hA : P.A = matrixQ G red blue)
    (base query : EncodedState P) (current : Row blue → YIndex P) :
    uniformStageX G red blue P base query current = nextXIndex P base.decode query.decode (decodeY P current) := by
  funext j
  cases j with
  | inl e =>
    rw [nextX_arc_recipe G red blue P hA]
    simp only [uniformStageX, primalMessageRecipe, ownTriple, exchange, sendYTriple, sendY,
      ownY_value, ownY_present]
    rfl
  | inr a =>
    rw [nextX_injection_recipe G red blue P hA]
    simp only [uniformStageX, primalMessageRecipe, ownTriple, ownY_value, ownY_present]
    simp only [potentialValue, Option.elim_none, present, Option.isSome_none, Bool.false_eq_true,
      if_false, zero_add, zero_sub, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rfl

theorem decodeX_arc (P : NetProblem G red blue) (r : ℕ) (hU : P.U = upperQ G red blue r)
    (x : Variable G red blue → XIndex P) (e : Arc G blue) :
    decodeX P x (.inl e) = primalValue P.n 4 (x (.inl e)) := by
  simp only [decodeX, Problem.grid, RationalGrids.grid, FiniteEvaluation.LogGrid.decode,
    primalValue, RationalGrids.decode, hU, upperQ]

theorem decodeX_injection (P : NetProblem G red blue) (r : ℕ) (hU : P.U = upperQ G red blue r)
    (x : Variable G red blue → XIndex P) (a : Injection red) :
    decodeX P x (.inr a) = primalValue P.n (r : ℚ) (x (.inr a)) := by
  simp only [decodeX, Problem.grid, RationalGrids.grid, FiniteEvaluation.LogGrid.decode,
    primalValue, RationalGrids.decode, hU, upperQ]

def ownInjection (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Variable G red blue → XIndex P) (v : Row blue) : Option (Triple (XIndex P)) :=
  if hv : v.val ∈ red then some (base.x (.inr ⟨v.val, hv⟩), query.x (.inr ⟨v.val, hv⟩),
    current (.inr ⟨v.val, hv⟩)) else none

theorem receive_incoming (P : NetProblem G red blue) (x : Variable G red blue → XIndex P)
    (v : Row blue) (u : IncomingNeighbor G blue v) :
    exchange G (sendX G red blue P x) v.val u.val = some (x (.inl (incoming G blue v u))) := by
  simp [exchange, sendX, u.property, incoming]

/-- The second exchange is followed by the fixed graph-independent dual
recipe. Its local arrays enumerate outgoing arcs and non-blue incoming arcs. -/
def uniformStageY (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P)
    (current : Variable G red blue → XIndex P) (v : Row blue) : YIndex P :=
  dualMessageRecipe P.n r (base.y v)
    (fun u : Neighbor G v.val =>
      (base.x (.inl (outgoing G blue v u)), query.x (.inl (outgoing G blue v u)), current (.inl (outgoing G blue v u))))
    (fun u : IncomingNeighbor G blue v => exchange G (sendXTriple G red blue P base query current) v.val u.val)
    (ownInjection G red blue P base query current v)

theorem uniformStageY_correct (P : NetProblem G red blue) (r : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (base query : EncodedState P) (current : Variable G red blue → XIndex P) :
    uniformStageY G red blue P r base query current =
      nextYIndex P base.decode query.decode (decodeX P current) := by
  funext v
  rw [nextY_recipe G red blue P hA]
  simp only [uniformStageY, dualMessageRecipe, EncodedState.decode]
  simp_rw [decodeX_arc G red blue P r hU]
  have hbase : injectionValue G red blue (decodeX P base.x) v =
      (ownInjection G red blue P base query current v).elim 0
        (fun i => primalValue P.n (r : ℚ) i.1) := by
    unfold injectionValue ownInjection
    split_ifs <;> simp only [Option.elim_some, Option.elim_none]
    exact decodeX_injection G red blue P r hU base.x _
  have hquery : injectionValue G red blue (decodeX P query.x) v =
      (ownInjection G red blue P base query current v).elim 0
        (fun i => primalValue P.n (r : ℚ) i.2.1) := by
    unfold injectionValue ownInjection
    split_ifs <;> simp only [Option.elim_some, Option.elim_none]
    exact decodeX_injection G red blue P r hU query.x _
  have hcurrent : injectionValue G red blue (decodeX P current) v =
      (ownInjection G red blue P base query current v).elim 0
        (fun i => primalValue P.n (r : ℚ) i.2.2) := by
    unfold injectionValue ownInjection
    split_ifs <;> simp only [Option.elim_some, Option.elim_none]
    exact decodeX_injection G red blue P r hU current _
  rw [hbase, hquery, hcurrent]
  have hr0 : ∀ u : IncomingNeighbor G blue v,
      (exchange G (sendXTriple G red blue P base query current) v.val u.val).1 =
        some (base.x (.inl (incoming G blue v u))) := fun u => receive_incoming G red blue P base.x v u
  have hr1 : ∀ u : IncomingNeighbor G blue v,
      (exchange G (sendXTriple G red blue P base query current) v.val u.val).2.1 =
        some (query.x (.inl (incoming G blue v u))) := fun u => receive_incoming G red blue P query.x v u
  have hr2 : ∀ u : IncomingNeighbor G blue v,
      (exchange G (sendXTriple G red blue P base query current) v.val u.val).2.2 =
        some (current (.inl (incoming G blue v u))) := fun u => receive_incoming G red blue P current v u
  simp_rw [hr0, hr1, hr2, Option.elim_some]
  rfl

/-- One alternation of the uniform local programs and their two exchanges. -/
def uniformAlternation (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P)
    (current : Row blue → YIndex P) : EncodedState P :=
  let x := uniformStageX G red blue P base query current
  ⟨x, uniformStageY G red blue P r base query x⟩

theorem uniformAlternation_eq (P : NetProblem G red blue) (r : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (base query : EncodedState P) (current : Row blue → YIndex P) :
    uniformAlternation G red blue P r base query current = alternation G red blue P base query current := by
  simp only [uniformAlternation, alternation, uniformStageX_correct G red blue P hA,
    uniformStageY_correct G red blue P r hA hU,
    stageX_correct G red blue P hA, stageY_correct G red blue P hA]

def uniformIterates (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P) :
    ℕ → Row blue → YIndex P
  | 0 => fun _ => zeroY P
  | t + 1 => (uniformAlternation G red blue P r base query (uniformIterates P r base query t)).y

theorem uniformIterates_eq (P : NetProblem G red blue) (r : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (base query : EncodedState P) :
    ∀ t, uniformIterates G red blue P r base query t = wireIterates G red blue P base query t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [uniformIterates, uniformAlternation_eq G red blue P r hA hU, ih, wireIterates]

def uniformStep (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P) : EncodedState P :=
  uniformAlternation G red blue P r base query
    (uniformIterates G red blue P r base query (Nat.clog 2 P.n + 5))

theorem uniformStep_eq (P : NetProblem G red blue) (r : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (base query : EncodedState P) :
    uniformStep G red blue P r base query = wireStep G red blue P base query := by
  simp only [uniformStep, uniformAlternation_eq G red blue P r hA hU,
    uniformIterates_eq G red blue P r hA hU, wireStep]

def uniformFull (P : NetProblem G red blue) (r : ℕ) : ℕ → EncodedState P
  | 0 => initial P
  | t + 1 =>
    let w := uniformFull P r t
    let z := uniformStep G red blue P r w w
    uniformStep G red blue P r w z

def uniformHalf (P : NetProblem G red blue) (r : ℕ) (t : ℕ) : EncodedState P :=
  let w := uniformFull G red blue P r t
  uniformStep G red blue P r w w

theorem uniformFull_eq (P : NetProblem G red blue) (r : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r) :
    ∀ t, uniformFull G red blue P r t = wireFull G red blue P t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp only [uniformFull, uniformStep_eq G red blue P r hA hU, ih, wireFull]

theorem uniformHalf_eq (P : NetProblem G red blue) (r : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r) (t : ℕ) :
    uniformHalf G red blue P r t = wireHalf G red blue P t := by
  simp only [uniformHalf, uniformStep_eq G red blue P r hA hU, uniformFull_eq G red blue P r hA hU, wireHalf]

/-- Local averaging and final grid rounding of the uniform protocol's owned
primal coordinates. -/
def uniformOutput (P : NetProblem G red blue) (r H : ℕ) (j : Variable G red blue) : ℚ :=
  let N := Parameters.iterations P.n H
  let x := (∑ t ∈ range N, (uniformHalf G red blue P r t).decode.x j) / (N : ℚ)
  outputDelta P.n * (Int.floor (x / outputDelta P.n) : ℚ)

theorem uniformOutput_eq (P : NetProblem G red blue) (r H : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r) :
    uniformOutput G red blue P r H = ComputableSteps.optimize P H := by
  have heq : uniformOutput G red blue P r H = protocolOutput G red blue P H := by
    funext j
    simp only [uniformOutput, uniformHalf_eq G red blue P r hA hU, protocolOutput]
  rw [heq]
  exact protocolOutput_eq G red blue P hA H

def uniformAlternationTranscript (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) : List (DirectedEdge G → Message G red blue P) :=
  [fun e => .inl (sendYTriple G red blue P base query current e),
   fun e => .inr (sendXTriple G red blue P base query (uniformStageX G red blue P base query current) e)]

def uniformPrefixTranscript (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P) :
    ℕ → List (DirectedEdge G → Message G red blue P)
  | 0 => []
  | t + 1 => uniformPrefixTranscript P r base query t ++
      uniformAlternationTranscript G red blue P base query (uniformIterates G red blue P r base query t)

theorem uniformPrefixTranscript_length (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P) :
    ∀ t, (uniformPrefixTranscript G red blue P r base query t).length = 2 * t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [uniformPrefixTranscript, uniformAlternationTranscript, ih, Nat.mul_add]

def uniformStepTranscript (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P) :
    List (DirectedEdge G → Message G red blue P) :=
  uniformPrefixTranscript G red blue P r base query (Parameters.alternations P.n)

theorem uniformStepTranscript_length (P : NetProblem G red blue) (r : ℕ) (base query : EncodedState P) :
    (uniformStepTranscript G red blue P r base query).length = 2 * Parameters.alternations P.n :=
  uniformPrefixTranscript_length G red blue P r base query _

def uniformTranscript (P : NetProblem G red blue) (r : ℕ) : ℕ → List (DirectedEdge G → Message G red blue P)
  | 0 => []
  | t + 1 => uniformTranscript P r t ++
      uniformStepTranscript G red blue P r (uniformFull G red blue P r t) (uniformFull G red blue P r t) ++
      uniformStepTranscript G red blue P r (uniformFull G red blue P r t) (uniformHalf G red blue P r t)

theorem uniformTranscript_length (P : NetProblem G red blue) (r : ℕ) :
    ∀ t, (uniformTranscript G red blue P r t).length = 4 * t * Parameters.alternations P.n := by
  intro t
  induction t with
  | zero => simp [uniformTranscript]
  | succ t ih =>
    simp only [uniformTranscript, List.length_append, ih, uniformStepTranscript_length]
    ring

/-- Concrete leaf implementation theorem: the fixed message recipes compute
the proved optimizer, and their actual transcript has the specified length. -/
theorem optimizer_implemented (P : NetProblem G red blue) (r H : ℕ)
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r) :
    uniformOutput G red blue P r H = ComputableSteps.optimize P H ∧
      (uniformTranscript G red blue P r (Parameters.iterations P.n H)).length ≤
        Parameters.optimizerRounds P.n H := by
  refine ⟨uniformOutput_eq G red blue P r H hA hU, ?_⟩
  rw [uniformTranscript_length]
  unfold Parameters.optimizerRounds
  nlinarith

/-- A primal message depends only on the variable stored at its sender. -/
theorem sendX_owned (P : NetProblem G red blue) (x x' : Variable G red blue → XIndex P)
    (e : DirectedEdge G)
    (h : ∀ j, owner G red blue j = e.val.1 → x j = x' j) :
    sendX G red blue P x e = sendX G red blue P x' e := by
  unfold sendX
  split_ifs with he
  · rfl
  · rw [h (.inl ⟨e.val, e.property, he⟩) rfl]

/-- A potential message depends only on the sender's own potential. -/
theorem sendY_owned (P : NetProblem G red blue) (y y' : Row blue → YIndex P)
    (e : DirectedEdge G) (h : ∀ v, v.val = e.val.1 → y v = y' v) :
    sendY G red blue P y e = sendY G red blue P y' e := by
  unfold sendY ownY
  split_ifs with he
  · rfl
  · rw [h ⟨e.val.1, he⟩ rfl]

section GraphLeaf

variable (r H : ℕ) (hn : 2 ≤ Fintype.card V) (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V)
variable (hd : Disjoint red blue) (hneighbors : ∀ v : V, ∃ u, G.Adj v u)

/-- The concrete graph subroutine. The analytical Problem wrapper is hidden;
local metadata are n, r, H, colors, and a node's incident ports. -/
def graphOutput : Variable G red blue → ℚ :=
  uniformOutput G red blue (ComputableGraph.problem G red blue r H hn hr hrn hd hneighbors) r H

def graphTranscript : List (DirectedEdge G →
    Message G red blue (ComputableGraph.problem G red blue r H hn hr hrn hd hneighbors)) :=
  uniformTranscript G red blue (ComputableGraph.problem G red blue r H hn hr hrn hd hneighbors) r
    (Parameters.iterations (Fintype.card V) H)

/-- Implementation certificate directly usable as the optimizer leaf of the
main distributed algorithm. Every invariant comes from the actual code. -/
theorem graph_optimizer_implemented :
    graphOutput G red blue r H hn hr hrn hd hneighbors =
      ComputableGraph.outputQ G red blue r H hn hr hrn hd hneighbors ∧
    (graphTranscript G red blue r H hn hr hrn hd hneighbors).length ≤
      Parameters.optimizerRounds (Fintype.card V) H :=
  optimizer_implemented G red blue
    (ComputableGraph.problem G red blue r H hn hr hrn hd hneighbors) r H rfl rfl

end GraphLeaf

end Congest.UniformProtocol
