import Congest.PhaseProbability
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# A typed language of uniform local network programs

Primitive code receives only the node's identifier, its neighbor identifiers,
its own memory, and its inbox. The graph is an interpreter argument, never
an argument to a data-producing primitive. Local random choices are sampled
independently at all nodes. A finite dependent choice tree carries the law
of a composite program even when local memory is an infinite type.
-/

namespace Congest.NetworkProgram

open Sampling

universe u

structure View (Id : Type u) where
  self : Id
  neighbors : Finset Id

abbrev Port {Id : Type u} (view : View Id) := {v : Id // v ∈ view.neighbors}

structure LocalRound {Id : Type u} (S T : View Id → Type u) (Message : Type u) where
  send : ∀ view, S view → Port view → Option Message
  update : ∀ view, S view → (Port view → Option Message) → T view

structure LocalDraw {Id : Type u} (S T : View Id → Type u) (Coin : Type u) [Fintype Coin] where
  law : ∀ view, S view → Distribution Coin
  update : ∀ view, S view → Coin → T view

inductive Program (Id : Type u) : (View Id → Type u) → (View Id → Type u) → Type (u + 1)
  | local {S T} (update : ∀ view, S view → T view) : Program Id S T
  | exchange {S T} (Message : Type u) (bits : ℕ) (encode : Message ↪ Fin (2 ^ bits))
      (round : LocalRound S T Message) : Program Id S T
  | draw {S T} (Coin : Type u) (finite : Fintype Coin)
      (random : @LocalDraw Id S T Coin finite) : Program Id S T
  | seq {S T U} (first : Program Id S T) (second : Program Id T U) : Program Id S U

namespace Program

variable {Id : Type u} [Fintype Id] [DecidableEq Id]

def view (G : SimpleGraph Id) [DecidableRel G.Adj] (v : Id) : View Id :=
  ⟨v, Finset.univ.filter (G.Adj v)⟩

abbrev Global (G : SimpleGraph Id) [DecidableRel G.Adj] (S : View Id → Type u) :=
  ∀ v, S (view G v)

abbrev DirectedEdge (G : SimpleGraph Id) := {e : Id × Id // G.Adj e.1 e.2}

theorem port_adj (G : SimpleGraph Id) [DecidableRel G.Adj] (v : Id) (w : Port (view G v)) :
    G.Adj v w.val := (Finset.mem_filter.mp w.property).2

def portEquivNeighbor (G : SimpleGraph Id) [DecidableRel G.Adj] (v : Id) :
    Port (view G v) ≃ {w : Id // G.Adj v w} where
  toFun w := ⟨w.val, port_adj G v w⟩
  invFun w := ⟨w.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reversePort (G : SimpleGraph Id) [DecidableRel G.Adj] (v : Id)
    (w : Port (view G v)) : Port (view G w.val) :=
  ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.symm (port_adj G v w)⟩⟩

def inbox (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} {Message : Type u} (round : LocalRound S T Message)
    (state : Global G S) (v : Id) : Port (view G v) → Option Message :=
  fun w => round.send (view G w.val) (state w.val) (reversePort G v w)

def roundEval (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} {Message : Type u} (round : LocalRound S T Message)
    (state : Global G S) : Global G T :=
  fun v => round.update (view G v) (state v) (inbox G round state v)

/-- Randomness is represented by a finite tree of local choices. The second
subprogram's distribution may depend on the first choices through memory. -/
def Choices {S T : View Id → Type u} : Program Id S T → Type u
  | .local _ => PUnit
  | .exchange _ _ _ _ => PUnit
  | .draw Coin _ _ => Id → Coin
  | .seq first second => Σ _ : Choices first, Choices second

noncomputable instance choicesFintype {S T : View Id → Type u} (program : Program Id S T) :
    Fintype program.Choices := by
  induction program with
  | «local» update => exact inferInstanceAs (Fintype PUnit)
  | exchange Message bits encode round => exact inferInstanceAs (Fintype PUnit)
  | draw Coin finite random => exact inferInstanceAs (Fintype (Id → Coin))
  | seq first second ihfirst ihsecond =>
      letI := ihfirst
      letI := ihsecond
      exact inferInstanceAs (Fintype (Σ _ : Choices first, Choices second))

def eval (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (choices : program.Choices) : Global G T :=
  match program with
  | .local update => fun v => update (view G v) (state v)
  | .exchange _ _ _ round => roundEval G round state
  | .draw _ _ random => fun v => random.update (view G v) (state v) (choices v)
  | .seq first second => eval G second (eval G first state choices.1) choices.2

@[simp] theorem eval_local (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (update : ∀ view, S view → T view)
    (state : Global G S) (choice : (Program.local update : Program Id S T).Choices) :
    eval G (.local update) state choice = fun v => update (view G v) (state v) := rfl

@[simp] theorem eval_exchange (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (Message : Type u) (bits : ℕ) (encode : Message ↪ Fin (2 ^ bits))
    (round : LocalRound S T Message) (state : Global G S)
    (choice : (Program.exchange Message bits encode round).Choices) :
    eval G (.exchange Message bits encode round) state choice = roundEval G round state := rfl

@[simp] theorem eval_seq (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T U : View Id → Type u} (first : Program Id S T) (second : Program Id T U)
    (state : Global G S) (choices : (first.seq second).Choices) :
    eval G (first.seq second) state choices =
      eval G second (eval G first state choices.1) choices.2 := rfl

noncomputable def law (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (program : Program Id S T) (state : Global G S) :
    Distribution program.Choices :=
  match program with
  | .local _ => Distribution.pure PUnit.unit
  | .exchange _ _ _ _ => Distribution.pure PUnit.unit
  | .draw _ _ random => Distribution.independent (fun v => random.law (view G v) (state v))
  | .seq first second =>
      (law G first state).sigma (fun choices => law G second (eval G first state choices))

noncomputable def expect (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (program : Program Id S T) (state : Global G S)
    (f : Global G T → ℝ) : ℝ :=
  (program.law G state).expect (fun choices => f (program.eval G state choices))

theorem expect_seq (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T U : View Id → Type u} (first : Program Id S T) (second : Program Id T U)
    (state : Global G S) (f : Global G U → ℝ) :
    (first.seq second).expect G state f =
      first.expect G state (fun middle => second.expect G middle f) := by
  unfold expect
  change ((law G first state).sigma (fun choices => law G second (eval G first state choices))).expect
    (fun choices => f (eval G second (eval G first state choices.1) choices.2)) = _
  rw [Distribution.expect_sigma]

def rounds {S T : View Id → Type u} : Program Id S T → ℕ
  | .local _ => 0
  | .exchange _ _ _ _ => 1
  | .draw _ _ _ => 0
  | .seq first second => first.rounds + second.rounds

def maxBits {S T : View Id → Type u} : Program Id S T → ℕ
  | .local _ => 0
  | .exchange _ bits _ _ => bits
  | .draw _ _ _ => 0
  | .seq first second => max first.maxBits second.maxBits

abbrev RoundTranscript (G : SimpleGraph Id) :=
  Σ bits : ℕ, DirectedEdge G → Option (Fin (2 ^ bits))

def transcript (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (choices : program.Choices) : List (RoundTranscript G) :=
  match program with
  | .local _ => []
  | .exchange _ bits encode round =>
      [⟨bits, fun e => (round.send (view G e.val.1) (state e.val.1)
        ⟨e.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩⟩).map encode⟩]
  | .draw _ _ _ => []
  | .seq first second =>
      transcript G first state choices.1 ++
        transcript G second (eval G first state choices.1) choices.2

theorem transcript_length (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (choices : program.Choices) :
    (program.transcript G state choices).length = program.rounds := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      simp only [transcript, List.length_append, ihfirst, ihsecond, rounds]

theorem transcript_bits (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (choices : program.Choices) :
    ∀ message ∈ program.transcript G state choices, message.1 ≤ program.maxBits := by
  induction program with
  | «local» update => simp [transcript]
  | exchange Message bits encode round => simp [transcript, maxBits]
  | draw Coin finite random => simp [transcript]
  | seq first second ihfirst ihsecond =>
      intro message hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact (ihfirst _ _ message hmem).trans (le_max_left _ _)
      · exact (ihsecond _ _ message hmem).trans (le_max_right _ _)

def iterate {S : View Id → Type u} (body : Program Id S S) : ℕ → Program Id S S
  | 0 => .local (fun _ state => state)
  | n + 1 => (iterate body n).seq body

@[simp] theorem eval_iterate_zero (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S : View Id → Type u} (body : Program Id S S) (state : Global G S)
    (choice : (body.iterate 0).Choices) : eval G (body.iterate 0) state choice = state := rfl

@[simp] theorem eval_iterate_succ (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S : View Id → Type u} (body : Program Id S S) (n : ℕ) (state : Global G S)
    (choices : (body.iterate (n + 1)).Choices) :
    eval G (body.iterate (n + 1)) state choices =
      eval G body (eval G (body.iterate n) state choices.1) choices.2 := rfl

theorem iterate_rounds {S : View Id → Type u} (body : Program Id S S) (n : ℕ) :
    (body.iterate n).rounds = n * body.rounds := by
  induction n with
  | zero => simp [iterate, rounds]
  | succ n ih => simp only [iterate, rounds, ih, Nat.add_mul, Nat.one_mul]

theorem iterate_bits {S : View Id → Type u} (body : Program Id S S) (n : ℕ) :
    (body.iterate n).maxBits ≤ body.maxBits := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact max_le ih le_rfl

/-- A round's output uses only its node's own memory and the messages sent
by its actual neighbors. This follows from the primitive's type, with no
graph-dependent locality premise supplied by a client. -/
theorem roundEval_local (G : SimpleGraph Id) [DecidableRel G.Adj]
    {S T : View Id → Type u} {Message : Type u} (round : LocalRound S T Message)
    (state state' : Global G S) (v : Id) (hself : state v = state' v)
    (hneighbors : ∀ w : Port (view G v), state w.val = state' w.val) :
    roundEval G round state v = roundEval G round state' v := by
  unfold roundEval
  rw [hself]
  congr 1
  funext w
  simp only [inbox, hneighbors w]

end Program
end Congest.NetworkProgram
