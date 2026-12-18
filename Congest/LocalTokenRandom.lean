import Congest.ProgramFrame
import Congest.IndependentTrajectories
import Congest.LocalWalkProgram

/-!
# Actual local random choices before each capped token batch

Every node samples independent destination coins. Only its resident active
tokens use them. A killed token is marked stopped, so it makes no further
request; retaining its inert local record agrees with the request-tape
semantics used by the capped-walk and immutable-pointer proofs.
-/

namespace Congest.LocalTokenRandom

open Sampling NetworkProgram NetworkProgram.Program LocalRandomness
open Finset

universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

structure Memory (Id Token : Type u) [Fintype Id] where
  blue : Bool
  policy : Distribution (Option Id)
  stopped : Finset Token
  walk : LocalWalkProgram.Memory Id Token

abbrev Frame (Id Token : Type u) [Fintype Id] : View Id → Type u :=
  fun _ => Memory Id Token

noncomputable def choose : LocalDraw (Frame Id Token) (Frame Id Token) (Token → Option Id) where
  law := fun _ memory => Distribution.independent (fun _ : Token => memory.policy)
  update := fun _ memory coins =>
    { memory with
      stopped := if memory.blue then memory.stopped else
        memory.stopped ∪ memory.walk.resident.filter (fun i => coins i = none)
      walk := { memory.walk with
        chosen := fun i => if i ∈ memory.walk.resident then
          if memory.blue || decide (i ∈ memory.stopped) then none else coins i
          else none } }

noncomputable def draw : Program Id (Frame Id Token) (Frame Id Token) :=
  .draw (Token → Option Id) inferInstance choose

def move (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    Program Id (Frame Id Token) (Frame Id Token) :=
  focus (fun _ memory => memory.walk)
    (fun _ memory walk => { memory with walk := walk })
    (LocalWalkProgram.batch B bits encode)

noncomputable def body (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    Program Id (Frame Id Token) (Frame Id Token) :=
  draw.seq (move B bits encode)

noncomputable def run (B bits T : ℕ) (encode : Token ↪ Fin (2^bits)) :
    Program Id (Frame Id Token) (Frame Id Token) := (body B bits encode).iterate T

theorem body_rounds (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (body (Id := Id) B bits encode).rounds = B := by
  simp [body, draw, rounds, move, focus_rounds, LocalWalkProgram.batch_rounds]

theorem body_bits (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (body (Id := Id) B bits encode).maxBits ≤ bits := by
  simpa [body, draw, maxBits, move, focus_bits] using
    LocalWalkProgram.batch_bits (Id := Id) B bits encode

theorem run_rounds (B bits T : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (run (Id := Id) B bits T encode).rounds = T*B := by
  rw [run, iterate_rounds, body_rounds]

theorem run_bits (B bits T : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (run (Id := Id) B bits T encode).maxBits ≤ bits :=
  (iterate_bits _ _).trans (body_bits B bits encode)

section Interpretation

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem body_blue (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (choices : (body B bits encode).Choices) (v : Id) :
    ((body B bits encode).eval G state choices v).blue = (state v).blue := by
  simp only [body, eval_seq, move, eval_focus]
  rfl

theorem body_policy (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (choices : (body B bits encode).Choices) (v : Id) :
    ((body B bits encode).eval G state choices v).policy = (state v).policy := by
  simp only [body, eval_seq, move, eval_focus]
  rfl

theorem run_blue (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (choices : (run B bits T encode).Choices) (v : Id) :
    ((run B bits T encode).eval G state choices v).blue = (state v).blue := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change ((body B bits encode).eval G ((run B bits T encode).eval G state choices.1)
        choices.2 v).blue = _
      rw [body_blue]
      exact ih choices.1

theorem run_policy (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (choices : (run B bits T encode).Choices) (v : Id) :
    ((run B bits T encode).eval G state choices v).policy = (state v).policy := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change ((body B bits encode).eval G ((run B bits T encode).eval G state choices.1)
        choices.2 v).policy = _
      rw [body_policy]
      exact ih choices.1

def coins (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (body (Id := Id) B bits encode).Choices) : Id → Token → Option Id := choices.1

/-- All unused coordinates have their ordinary independent law. This is
what permits coupling tokens discarded by congestion to ideal ghost walks. -/
theorem coins_expect (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (f : (Id → Token → Option Id) → ℝ) :
    ((body B bits encode).law G state).expect (fun choice => f (coins B bits encode choice)) =
      (nodeLaw (fun v (_ : Token) => (state v).policy)).expect f := by
  change (((draw (Id := Id) (Token := Token)).law G state).sigma
    (fun choice => (move B bits encode).law G
      ((draw (Id := Id) (Token := Token)).eval G state choice))).expect
        (fun choice => f choice.1) = _
  rw [Distribution.expect_sigma]
  simp only [Distribution.expect_const]
  rfl

end Interpretation

noncomputable section

/-- Ideal one-token state, with dead tokens `none` and blue states absorbing. -/
def kernel (blue : Id → Bool) (policy : Id → Distribution (Option Id))
    (_t : ℕ) (position : Option Id) : Distribution (Option Id) :=
  match position with
  | none => Distribution.pure none
  | some v => if blue v then Distribution.pure (some v) else policy v

def owner (blue : Id → Bool) (position : Token → Option Id) : Token → Option Id :=
  fun i => match position i with
    | none => none
    | some v => if blue v then none else some v

def next (blue : Id → Bool) (position : Token → Option Id)
    (samples : Id → Token → Option Id) : Token → Option Id :=
  optionalSelected (owner blue position) position samples

theorem next_law (blue : Id → Bool) (policy : Id → Distribution (Option Id))
    (position : Token → Option Id) :
    (nodeLaw (fun v (_ : Token) => policy v)).map (next blue position) =
      Distribution.independent (fun i => kernel blue policy 0 (position i)) := by
  unfold LocalTokenRandom.next
  rw [optional_law]
  congr 1
  funext i
  cases hp : position i with
  | none => simp [optionalKernel, owner, hp, kernel]
  | some v => cases hb : blue v <;> simp [optionalKernel, owner, hp, hb, kernel]

theorem next_expect (blue : Id → Bool) (policy : Id → Distribution (Option Id))
    (position : Token → Option Id) (f : (Token → Option Id) → ℝ) :
    (nodeLaw (fun v (_ : Token) => policy v)).expect (fun samples => f (next blue position samples)) =
      (Distribution.independent (fun i => kernel blue policy 0 (position i))).expect f := by
  rw [← Distribution.expect_map, next_law]

/-- An analysis-only reconstruction from the actual local choice tree.
Dropped tokens may keep walking here, using unused independent coins.
This reconstruction is never stored in a node's memory. -/
def ghost (blue : Id → Bool) (initial : Token → Option Id)
    (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    (T : ℕ) → (run (Id := Id) B bits T encode).Choices → Fin (T+1) → Token → Option Id
  | 0, _ => fun _ => initial
  | T+1, choices =>
      let past := ghost blue initial B bits encode T choices.1
      Fin.snoc past (next blue (past (Fin.last T)) (coins B bits encode choices.2))

section GhostLaw

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

/-- The full ideal history reconstructed from real local program choices has
exactly the independent-token Markov law, even on rejected executions. -/
theorem ghost_expect (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (initial : Token → Option Id)
    (f : (Fin (T+1) → Token → Option Id) → ℝ) :
    ((run B bits T encode).law G state).expect
      (fun choices => f (ghost (fun v => (state v).blue) initial B bits encode T choices)) =
      ((Distribution.pure initial).trajectories
        (IndependentTrajectories.jointKernel
          (fun (_ : Token) => kernel (fun v => (state v).blue) (fun v => (state v).policy))) T).expect f := by
  induction T with
  | zero =>
      simp only [run, iterate, law, ghost, Distribution.trajectories,
        Distribution.expect_map, Distribution.expect_pure]
  | succ T ih =>
      let blue := fun v => (state v).blue
      let policy := fun v => (state v).policy
      let K := IndependentTrajectories.jointKernel (fun (_ : Token) => kernel blue policy)
      change (((run B bits T encode).law G state).sigma
        (fun past => (body B bits encode).law G ((run B bits T encode).eval G state past))).expect
          (fun choices => f (Fin.snoc (ghost blue initial B bits encode T choices.1)
            (next blue ((ghost blue initial B bits encode T choices.1) (Fin.last T))
              (coins B bits encode choices.2)))) = _
      rw [Distribution.expect_sigma]
      have hstep (past : (run (Id := Id) B bits T encode).Choices) :
          ((body B bits encode).law G ((run B bits T encode).eval G state past)).expect
            (fun choice => f (Fin.snoc (ghost blue initial B bits encode T past)
              (next blue (ghost blue initial B bits encode T past (Fin.last T))
                (coins B bits encode choice)))) =
          (K T (ghost blue initial B bits encode T past (Fin.last T))).expect
            (fun following => f (Fin.snoc (ghost blue initial B bits encode T past) following)) := by
        rw [coins_expect G B bits encode ((run B bits T encode).eval G state past)
          (fun samples => f (Fin.snoc (ghost blue initial B bits encode T past)
            (next blue (ghost blue initial B bits encode T past (Fin.last T)) samples)))]
        simp_rw [run_policy]
        exact next_expect (Token := Token) blue policy
          (ghost blue initial B bits encode T past (Fin.last T))
          (fun following => f (Fin.snoc (ghost blue initial B bits encode T past) following))
      simp_rw [hstep]
      have h := ih (fun past => (K T (past (Fin.last T))).expect
        (fun following => f (Fin.snoc past following)))
      simpa only [Distribution.trajectories, Distribution.expect_bind, Distribution.expect_map]
        using h

theorem ghost_law (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (initial : Token → Option Id) :
    ((run B bits T encode).law G state).map
      (ghost (fun v => (state v).blue) initial B bits encode T) =
      (Distribution.pure initial).trajectories
        (IndependentTrajectories.jointKernel
          (fun (_ : Token) => kernel (fun v => (state v).blue) (fun v => (state v).policy))) T := by
  apply distribution_eq_of_expect
  intro f
  rw [Distribution.expect_map]
  exact ghost_expect G B bits T encode state initial f

end GhostLaw

end
end Congest.LocalTokenRandom
