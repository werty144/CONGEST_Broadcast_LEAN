import Congest.ComputableLocality
import Congest.ComputableGraph

/-!
# Explicit neighbor exchanges for the rational optimizer

Rows are owned by their vertices. Arc variables are owned by their tails;
injection variables are owned by their red vertices. Each alternation consists
of a broadcast of three potential indices followed by an exchange of three
arc-variable indices. Receivers compute only from their own memory and their
neighbor inboxes.
-/

namespace Congest.ComputableProtocol

open Finset
open ComputableSteps ComputableLocality NetworkMatrix

section Encoding

variable {R J : Type*} [Fintype R] [Fintype J]

abbrev XIndex (P : Problem R J) := Fin (RationalGrids.xCount P.n + 1)
abbrev YIndex (P : Problem R J) := Fin (Grids.ySize P.n + 1)

structure EncodedState (P : Problem R J) where
  x : J → XIndex P
  y : R → YIndex P

def decodeX (P : Problem R J) (x : J → XIndex P) (j : J) : ℚ := (P.grid j).decode (x j)

def decodeY (P : Problem R J) (y : R → YIndex P) (v : R) : ℚ :=
  RationalGrids.decode (-1) 1 (Grids.ySize P.n) (y v).val

theorem decodeY_mem (P : Problem R J) (y : R → YIndex P) (v : R) :
    |decodeY P y v| ≤ 1 := by
  have hN : (0 : ℚ) < Grids.ySize P.n := by exact_mod_cast Grids.ySize_pos P.n_pos
  have hi : ((y v).val : ℚ) ≤ (Grids.ySize P.n : ℚ) := by
    exact_mod_cast Nat.le_of_lt_succ (y v).isLt
  have hn : (0 : ℚ) ≤ (y v).val := by positivity
  have hdiv : (0 : ℚ) ≤ 2 * (y v).val / (Grids.ySize P.n : ℚ) := by positivity
  have hdiv' : (2 : ℚ) * (y v).val / (Grids.ySize P.n : ℚ) ≤ 2 := by
    apply (div_le_iff₀ hN).2
    linarith
  simp only [decodeY, RationalGrids.decode]
  norm_num only at ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def EncodedState.decode {P : Problem R J} (s : EncodedState P) : QState P where
  x := decodeX P s.x
  y := decodeY P s.y
  x_mem j := (P.grid j).decode_mem (s.x j)
  y_mem := decodeY_mem P s.y

theorem qState_ext {P : Problem R J} (s t : QState P) (hx : s.x = t.x) (hy : s.y = t.y) : s = t := by
  cases s
  cases t
  cases hx
  cases hy
  rfl

def zeroY (P : Problem R J) : YIndex P :=
  ⟨262144 * P.n^3, by unfold Grids.ySize; omega⟩

theorem decode_zeroY (P : Problem R J) :
    decodeY P (fun _ => zeroY P) = 0 := by
  funext v
  simp only [Pi.zero_apply]
  have hn : (P.n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt P.n_pos
  unfold decodeY zeroY RationalGrids.decode Grids.ySize
  push_cast
  field_simp
  <;> ring

def initial (P : Problem R J) : EncodedState P where
  x := fun _ => 0
  y := fun _ => zeroY P

theorem initial_decode (P : Problem R J) : (initial P).decode = QState.initial P := by
  apply qState_ext
  · funext j
    exact (P.grid j).decode_first
  · exact decode_zeroY P

theorem decode_nextX (P : Problem R J) (base query : QState P) (y : R → ℚ) :
    decodeX P (nextXIndex P base query y) = nextX P base query y := by
  funext j
  exact nextX_decode P base query y j

theorem decode_nextY (P : Problem R J) (base query : QState P) (x : J → ℚ) :
    decodeY P (nextYIndex P base query x) = nextY P base query x := by
  funext v
  exact nextY_decode P base query x v

end Encoding

section Network

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]

abbrev NetProblem := Problem (Row blue) (Variable G red blue)

def owner : Variable G red blue → V
  | .inl e => e.val.1
  | .inr a => a.val

abbrev Neighbor (u : V) := {v : V // G.Adj u v}
abbrev DirectedEdge := {e : V × V // G.Adj e.1 e.2}
abbrev Inbox (Payload : Type*) (u : V) := Neighbor G u → Payload

/-- One synchronous graph exchange. The inbox at u gets the message that
each adjacent v sent on its directed edge (v,u). -/
def exchange {Payload : Type*} (send : DirectedEdge G → Payload) (u : V) : Inbox G Payload u :=
  fun v => send ⟨(v.val, u), G.symm v.property⟩

def ownY (P : NetProblem G red blue) (y : Row blue → YIndex P) (u : V) : Option (YIndex P) :=
  if hu : u ∉ blue then some (y ⟨u, hu⟩) else none

def sendY (P : NetProblem G red blue) (y : Row blue → YIndex P) (e : DirectedEdge G) :
    Option (YIndex P) := ownY G red blue P y e.val.1

def rowView (P : NetProblem G red blue) (u : V) (own : Option (YIndex P))
    (inbox : Inbox G (Option (YIndex P)) u) (v : Row blue) : YIndex P :=
  if v.val = u then own.getD 0
  else if hv : G.Adj u v.val then (inbox ⟨v.val, hv⟩).getD 0
  else 0

theorem rowView_correct (P : NetProblem G red blue) (y : Row blue → YIndex P)
    (u : V) (v : Row blue) (hlocal : v.val = u ∨ G.Adj u v.val) :
    rowView G red blue P u (ownY G red blue P y u)
      (exchange G (sendY G red blue P y) u) v = y v := by
  by_cases h : v.val = u
  · subst u
    simp [rowView, ownY, v.property]
  · have hadj : G.Adj u v.val := hlocal.resolve_left h
    simp [rowView, h, hadj, exchange, sendY, ownY, v.property]

abbrev Owned (u : V) := {j : Variable G red blue // owner G red blue j = u}

def ownX (P : NetProblem G red blue) (x : Variable G red blue → XIndex P) (u : V) :
    Owned G red blue u → XIndex P := fun j => x j.val

def ownVariableView (P : NetProblem G red blue) (u : V) (own : Owned G red blue u → XIndex P)
    (j : Variable G red blue) : XIndex P :=
  if hj : owner G red blue j = u then own ⟨j, hj⟩ else 0

theorem ownVariableView_correct (P : NetProblem G red blue) (x : Variable G red blue → XIndex P)
    (j : Variable G red blue) :
    ownVariableView G red blue P (owner G red blue j)
      (ownX G red blue P x (owner G red blue j)) j = x j := by
  simp [ownVariableView, ownX]

def sendX (P : NetProblem G red blue) (x : Variable G red blue → XIndex P) (e : DirectedEdge G) :
    Option (XIndex P) :=
  if he : e.val.1 ∉ blue then some (x (.inl ⟨e.val, e.property, he⟩)) else none

def variableView (P : NetProblem G red blue) (u : V) (own : Owned G red blue u → XIndex P)
    (inbox : Inbox G (Option (XIndex P)) u) (j : Variable G red blue) : XIndex P :=
  if hj : owner G red blue j = u then own ⟨j, hj⟩
  else match j with
    | .inl e => if he : G.Adj u e.val.1 then (inbox ⟨e.val.1, he⟩).getD 0 else 0
    | .inr _ => 0

theorem matrixQ_support (v : Row blue) (j : Variable G red blue)
    (h : ComputableGraph.matrixQ G red blue v j ≠ 0) :
    match j with
    | .inl e => v.val = e.val.1 ∨ v.val = e.val.2
    | .inr a => v.val = a.val := by
  cases j with
  | inl e =>
    by_contra hn
    have h1 := (not_or.mp hn).1
    have h2 := (not_or.mp hn).2
    simp [ComputableGraph.matrixQ, ComputableGraph.deltaQ, h1, h2] at h
  | inr a =>
    by_contra hn
    simp [ComputableGraph.matrixQ, ComputableGraph.deltaQ, hn] at h

theorem rowView_support (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue)
    (y : Row blue → YIndex P) (j : Variable G red blue) (v : Row blue)
    (h : P.A v j ≠ 0) :
    rowView G red blue P (owner G red blue j) (ownY G red blue P y (owner G red blue j))
      (exchange G (sendY G red blue P y) (owner G red blue j)) v = y v := by
  apply rowView_correct
  rw [hA] at h
  have hs := matrixQ_support G red blue v j h
  cases j with
  | inl e =>
    rcases hs with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by change G.Adj e.val.1 v.val; rw [h2]; exact e.property.1)
  | inr a => exact Or.inl hs

theorem variableView_support (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue)
    (x : Variable G red blue → XIndex P) (v : Row blue) (j : Variable G red blue)
    (h : P.A v j ≠ 0) :
    variableView G red blue P v.val (ownX G red blue P x v.val)
      (exchange G (sendX G red blue P x) v.val) j = x j := by
  by_cases hj : owner G red blue j = v.val
  · simp [variableView, hj, ownX]
  · rw [hA] at h
    have hs := matrixQ_support G red blue v j h
    cases j with
    | inl e =>
      have hhead : v.val = e.val.2 := hs.resolve_left (by simpa [owner] using Ne.symm hj)
      have hadj : G.Adj v.val e.val.1 := by rw [hhead]; exact G.symm e.property.1
      simp only [variableView, hj, ↓reduceDIte, hadj, Option.getD]
      simp [exchange, sendX, e.property.2, ownX, hhead]
    | inr a => exact False.elim (hj hs.symm)

abbrev Triple (T : Type*) := T × T × T

def sendYTriple (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) (e : DirectedEdge G) : Triple (Option (YIndex P)) :=
  (sendY G red blue P base.y e, sendY G red blue P query.y e, sendY G red blue P current e)

/-- The primal local update receives only the owner's memory and one inbox
of potential-index triples from its neighbors. -/
def localX (P : NetProblem G red blue) (u : V)
    (baseX queryX : Owned G red blue u → XIndex P)
    (baseY queryY currentY : Option (YIndex P))
    (inbox : Inbox G (Triple (Option (YIndex P))) u) (j : Owned G red blue u) : XIndex P :=
  let b : EncodedState P :=
    ⟨ownVariableView G red blue P u baseX, rowView G red blue P u baseY (fun v => (inbox v).1)⟩
  let q : EncodedState P :=
    ⟨ownVariableView G red blue P u queryX, rowView G red blue P u queryY (fun v => (inbox v).2.1)⟩
  nextXIndex P b.decode q.decode
    (decodeY P (rowView G red blue P u currentY (fun v => (inbox v).2.2))) j.val

def stageX (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) (j : Variable G red blue) : XIndex P :=
  let u := owner G red blue j
  localX G red blue P u (ownX G red blue P base.x u) (ownX G red blue P query.x u)
    (ownY G red blue P base.y u) (ownY G red blue P query.y u) (ownY G red blue P current u)
    (exchange G (sendYTriple G red blue P base query current) u) ⟨j, rfl⟩

theorem stageX_correct (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue)
    (base query : EncodedState P) (current : Row blue → YIndex P) :
    stageX G red blue P base query current =
      nextXIndex P base.decode query.decode (decodeY P current) := by
  funext j
  unfold stageX localX
  apply nextXIndex_local
  · change (P.grid j).decode (ownVariableView G red blue P (owner G red blue j)
      (ownX G red blue P base.x (owner G red blue j)) j) = _
    rw [ownVariableView_correct]
    rfl
  · intro v hv
    change RationalGrids.decode (-1) 1 (Grids.ySize P.n)
      (rowView G red blue P (owner G red blue j) (ownY G red blue P base.y (owner G red blue j))
        (exchange G (sendY G red blue P base.y) (owner G red blue j)) v).val = _
    rw [rowView_support G red blue P hA base.y j v hv]
    rfl
  · intro v hv
    change RationalGrids.decode (-1) 1 (Grids.ySize P.n)
      (rowView G red blue P (owner G red blue j) (ownY G red blue P query.y (owner G red blue j))
        (exchange G (sendY G red blue P query.y) (owner G red blue j)) v).val = _
    rw [rowView_support G red blue P hA query.y j v hv]
    rfl
  · intro v hv
    change RationalGrids.decode (-1) 1 (Grids.ySize P.n)
      (rowView G red blue P (owner G red blue j) (ownY G red blue P current (owner G red blue j))
        (exchange G (sendY G red blue P current) (owner G red blue j)) v).val = _
    rw [rowView_support G red blue P hA current j v hv]
    rfl

def sendXTriple (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Variable G red blue → XIndex P) (e : DirectedEdge G) : Triple (Option (XIndex P)) :=
  (sendX G red blue P base.x e, sendX G red blue P query.x e, sendX G red blue P current e)

/-- The dual local update uses its own dual coordinate and its owned primal
coordinates, plus one inbox of primal-index triples. -/
def localY (P : NetProblem G red blue) (v : Row blue)
    (baseX queryX currentX : Owned G red blue v.val → XIndex P) (baseY : YIndex P)
    (inbox : Inbox G (Triple (Option (XIndex P))) v.val) : YIndex P :=
  let b : EncodedState P :=
    ⟨variableView G red blue P v.val baseX (fun u => (inbox u).1),
      fun r => if r = v then baseY else 0⟩
  let q : EncodedState P :=
    ⟨variableView G red blue P v.val queryX (fun u => (inbox u).2.1), fun _ => 0⟩
  nextYIndex P b.decode q.decode
    (decodeX P (variableView G red blue P v.val currentX (fun u => (inbox u).2.2))) v

def stageY (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Variable G red blue → XIndex P) (v : Row blue) : YIndex P :=
  localY G red blue P v (ownX G red blue P base.x v.val) (ownX G red blue P query.x v.val)
    (ownX G red blue P current v.val) (base.y v)
    (exchange G (sendXTriple G red blue P base query current) v.val)

theorem stageY_correct (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue)
    (base query : EncodedState P) (current : Variable G red blue → XIndex P) :
    stageY G red blue P base query current =
      nextYIndex P base.decode query.decode (decodeX P current) := by
  funext v
  unfold stageY localY
  apply nextYIndex_local
  · simp [EncodedState.decode, decodeY]
  · intro j hj
    change (P.grid j).decode (variableView G red blue P v.val (ownX G red blue P base.x v.val)
      (exchange G (sendX G red blue P base.x) v.val) j) = _
    rw [variableView_support G red blue P hA base.x v j hj]
    rfl
  · intro j hj
    change (P.grid j).decode (variableView G red blue P v.val (ownX G red blue P query.x v.val)
      (exchange G (sendX G red blue P query.x) v.val) j) = _
    rw [variableView_support G red blue P hA query.x v j hj]
    rfl
  · intro j hj
    change (P.grid j).decode (variableView G red blue P v.val (ownX G red blue P current v.val)
      (exchange G (sendX G red blue P current) v.val) j) = _
    rw [variableView_support G red blue P hA current v j hj]
    rfl

/-- Two actual exchanges, followed by the specified local updates. -/
def alternation (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) : EncodedState P :=
  let x := stageX G red blue P base query current
  ⟨x, stageY G red blue P base query x⟩

theorem alternation_x (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue)
    (base query : EncodedState P) (current : Row blue → YIndex P) :
    (alternation G red blue P base query current).decode.x =
      nextX P base.decode query.decode (decodeY P current) := by
  change decodeX P (stageX G red blue P base query current) = _
  rw [stageX_correct G red blue P hA, decode_nextX]

theorem alternation_y (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue)
    (base query : EncodedState P) (current : Row blue → YIndex P) :
    (alternation G red blue P base query current).decode.y =
      nextY P base.decode query.decode (nextX P base.decode query.decode (decodeY P current)) := by
  change decodeY P (stageY G red blue P base query (stageX G red blue P base query current)) = _
  rw [stageY_correct G red blue P hA, stageX_correct G red blue P hA, decode_nextX, decode_nextY]

def wireIterates (P : NetProblem G red blue) (base query : EncodedState P) :
    ℕ → Row blue → YIndex P
  | 0 => fun _ => zeroY P
  | t + 1 => (alternation G red blue P base query (wireIterates P base query t)).y

theorem wireIterates_decode (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue) (base query : EncodedState P) :
    ∀ t, decodeY P (wireIterates G red blue P base query t) =
      ComputableSteps.iterates P base.decode query.decode t := by
  intro t
  induction t with
  | zero => exact decode_zeroY P
  | succ t ih =>
    change (alternation G red blue P base query (wireIterates G red blue P base query t)).decode.y = _
    rw [alternation_y G red blue P hA, ih]
    rfl

def wireStep (P : NetProblem G red blue) (base query : EncodedState P) : EncodedState P :=
  alternation G red blue P base query (wireIterates G red blue P base query (Nat.clog 2 P.n + 5))

theorem wireStep_decode (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue) (base query : EncodedState P) :
    (wireStep G red blue P base query).decode = ComputableSteps.step P base.decode query.decode := by
  apply qState_ext
  · change (alternation G red blue P base query _).decode.x = _
    rw [alternation_x G red blue P hA, wireIterates_decode G red blue P hA]
    rfl
  · change (alternation G red blue P base query _).decode.y = _
    rw [alternation_y G red blue P hA, wireIterates_decode G red blue P hA]
    rfl

def wireFull (P : NetProblem G red blue) : ℕ → EncodedState P
  | 0 => initial P
  | t + 1 =>
    let w := wireFull P t
    let z := wireStep G red blue P w w
    wireStep G red blue P w z

def wireHalf (P : NetProblem G red blue) (t : ℕ) : EncodedState P :=
  let w := wireFull G red blue P t
  wireStep G red blue P w w

theorem wireFull_decode (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue) :
    ∀ t, (wireFull G red blue P t).decode = ComputableSteps.fullIterates P t := by
  intro t
  induction t with
  | zero => exact initial_decode P
  | succ t ih =>
    simp only [wireFull, wireStep_decode G red blue P hA, ih, ComputableSteps.fullIterates]

theorem wireHalf_decode (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue) (t : ℕ) :
    (wireHalf G red blue P t).decode = ComputableSteps.halfIterate P t := by
  simp only [wireHalf, wireStep_decode G red blue P hA, wireFull_decode G red blue P hA,
    ComputableSteps.halfIterate]

def protocolOutput (P : NetProblem G red blue) (H : ℕ) (j : Variable G red blue) : ℚ :=
  let N := Parameters.iterations P.n H
  let x := (∑ t ∈ range N, (wireHalf G red blue P t).decode.x j) / (N : ℚ)
  outputDelta P.n * (Int.floor (x / outputDelta P.n) : ℚ)

theorem protocolOutput_eq (P : NetProblem G red blue)
    (hA : P.A = ComputableGraph.matrixQ G red blue) (H : ℕ) :
    protocolOutput G red blue P H = ComputableSteps.optimize P H := by
  funext j
  simp only [protocolOutput, wireHalf_decode G red blue P hA, ComputableSteps.optimize, averageX]

/-- A round contains exactly one bounded tuple on each directed graph edge. -/
abbrev Message (P : NetProblem G red blue) :=
  Sum (Triple (Option (YIndex P))) (Triple (Option (XIndex P)))

def alternationTranscript (P : NetProblem G red blue) (base query : EncodedState P)
    (current : Row blue → YIndex P) : List (DirectedEdge G → Message G red blue P) :=
  [fun e => .inl (sendYTriple G red blue P base query current e),
   fun e => .inr (sendXTriple G red blue P base query (stageX G red blue P base query current) e)]

def prefixTranscript (P : NetProblem G red blue) (base query : EncodedState P) :
    ℕ → List (DirectedEdge G → Message G red blue P)
  | 0 => []
  | t + 1 => prefixTranscript P base query t ++
      alternationTranscript G red blue P base query (wireIterates G red blue P base query t)

theorem prefixTranscript_length (P : NetProblem G red blue) (base query : EncodedState P) :
    ∀ t, (prefixTranscript G red blue P base query t).length = 2 * t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [prefixTranscript, alternationTranscript, ih, Nat.mul_add]

def stepTranscript (P : NetProblem G red blue) (base query : EncodedState P) :
    List (DirectedEdge G → Message G red blue P) :=
  prefixTranscript G red blue P base query (Parameters.alternations P.n)

theorem stepTranscript_length (P : NetProblem G red blue) (base query : EncodedState P) :
    (stepTranscript G red blue P base query).length = 2 * Parameters.alternations P.n :=
  prefixTranscript_length G red blue P base query _

def fullTranscript (P : NetProblem G red blue) : ℕ → List (DirectedEdge G → Message G red blue P)
  | 0 => []
  | t + 1 => fullTranscript P t ++
      stepTranscript G red blue P (wireFull G red blue P t) (wireFull G red blue P t) ++
      stepTranscript G red blue P (wireFull G red blue P t) (wireHalf G red blue P t)

theorem fullTranscript_length (P : NetProblem G red blue) :
    ∀ t, (fullTranscript G red blue P t).length = 4 * t * Parameters.alternations P.n := by
  intro t
  induction t with
  | zero => simp [fullTranscript]
  | succ t ih =>
    simp only [fullTranscript, List.length_append, ih, stepTranscript_length]
    ring

theorem optimizer_round_bound (P : NetProblem G red blue) (H : ℕ) :
    (fullTranscript G red blue P (Parameters.iterations P.n H)).length ≤
      Parameters.optimizerRounds P.n H := by
  rw [fullTranscript_length]
  unfold Parameters.optimizerRounds
  nlinarith

end Network
end Congest.ComputableProtocol
