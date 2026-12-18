import Congest.GuardedProgram
import Congest.FiniteDoubling

/-!
# A local outer controller with fixed budgets and a permanent halt flag

Every attempt is an actual program. Padding makes its physical round count
equal to the known charge. The local controller runs the program while it
is active, records the local result of a completed global check, and freezes
its entire state after halting. A finite static schedule suffices: later
blocks are silent, and the elapsed counter records precisely the prefix
through the first successful attempt.
-/

namespace Congest.ControlLoop

open NetworkProgram Sampling
universe u

variable {Id : Type u} [Fintype Id] [DecidableEq Id]

structure Memory (Core : View Id → Type u) (view : View Id) where
  core : Core view
  halted : Bool
  elapsed : ℕ
  attempts : ℕ

def idleRound (S : View Id → Type u) : LocalRound S S (ULift.{u} (Fin 1)) where
  send _ _ _ := none
  update _ state _ := state

def idle (S : View Id → Type u) (rounds : ℕ) : Program Id S S :=
  (Program.exchange (ULift.{u} (Fin 1)) 0 Equiv.ulift.toEmbedding (idleRound S)).iterate rounds

theorem idle_rounds (S : View Id → Type u) (t : ℕ) : (idle S t).rounds = t := by
  simp only [idle,Program.iterate_rounds,Program.rounds,Nat.mul_one]

theorem idle_bits (S : View Id → Type u) (t : ℕ) : (idle S t).maxBits = 0 := by
  exact Nat.eq_zero_of_le_zero (Program.iterate_bits _ _)

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem eval_idle (S : View Id → Type u) (t : ℕ) (state : Program.Global G S)
    (choices : (idle S t).Choices) : (idle S t).eval G state choices = state := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (idle S t).eval G state choices.1 = state
      exact ih choices.1

theorem expect_idle (S : View Id → Type u) (t : ℕ) (state : Program.Global G S)
    (f : Program.Global G S → ℝ) : (idle S t).expect G state f = f state :=
  Program.expect_deterministic G (idle S t) state state (fun choices _ => eval_idle G S t state choices) f

def padded {S : View Id → Type u} (body : Program Id S S) (charge : ℕ) : Program Id S S :=
  body.seq (idle S (charge-body.rounds))

theorem padded_rounds {S : View Id → Type u} (body : Program Id S S) (charge : ℕ)
    (hcharge : body.rounds ≤ charge) : (padded body charge).rounds = charge := by
  simp only [padded,Program.rounds,idle_rounds]
  omega

theorem padded_bits {S : View Id → Type u} (body : Program Id S S) (charge : ℕ) :
    (padded body charge).maxBits = body.maxBits := by
  simp only [padded,Program.maxBits,idle_bits,Nat.max_zero]

theorem expect_padded {S : View Id → Type u} (body : Program Id S S) (charge : ℕ)
    (state : Program.Global G S) (f : Program.Global G S → ℝ) :
    (padded body charge).expect G state f = body.expect G state f := by
  rw [padded,Program.expect_seq]
  congr 1
  funext middle
  exact expect_idle G S _ middle f

def execute {Core : View Id → Type u} (body : Program Id Core Core) :
    Program Id (Memory Core) (Memory Core) :=
  Program.focus (fun _ memory => (memory.halted,memory.core))
    (fun _ original result => {original with core := result.2}) (Program.freeze body)

def finish {Core : View Id → Type u} (success : ∀ view, Core view → Bool) (charge : ℕ) :
    Program Id (Memory Core) (Memory Core) :=
  .local (fun view memory => if memory.halted then memory else
    { memory with
      halted := success view memory.core
      elapsed := memory.elapsed+charge
      attempts := memory.attempts+1 })

def attempt {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ) : Program Id (Memory Core) (Memory Core) :=
  (execute (padded body charge)).seq (finish success charge)

theorem execute_rounds {Core : View Id → Type u} (body : Program Id Core Core) :
    (execute body).rounds = body.rounds := by rw [execute,Program.focus_rounds,Program.freeze_rounds]

theorem execute_bits {Core : View Id → Type u} (body : Program Id Core Core) :
    (execute body).maxBits = body.maxBits := by rw [execute,Program.focus_bits,Program.freeze_bits]

theorem attempt_rounds {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ) (hcharge : body.rounds ≤ charge) :
    (attempt body success charge).rounds = charge := by
  simp only [attempt,Program.rounds,finish,execute_rounds,padded_rounds body charge hcharge,Nat.add_zero]

theorem attempt_bits {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ) :
    (attempt body success charge).maxBits = body.maxBits := by
  simp only [attempt,Program.maxBits,finish,execute_bits,padded_bits,Nat.max_zero]

theorem eval_execute_halted {Core : View Id → Type u} (body : Program Id Core Core)
    (state : Program.Global G (Memory Core)) (hhalted : ∀ v, (state v).halted = true)
    (choices : (execute body).Choices) : (execute body).eval G state choices = state := by
  simp only [execute,Program.eval_focus]
  rw [Program.eval_freeze_halted G body _ hhalted]

theorem eval_attempt_halted {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Program.Global G (Memory Core)) (hhalted : ∀ v, (state v).halted = true)
    (choices : (attempt body success charge).Choices) :
    (attempt body success charge).eval G state choices = state := by
  simp only [attempt,Program.eval_seq]
  rw [eval_execute_halted G _ state hhalted]
  funext v
  simp only [finish,Program.eval_local,hhalted,if_true]

theorem expect_execute_active {Core : View Id → Type u} (body : Program Id Core Core)
    (state : Program.Global G (Memory Core)) (hactive : ∀ v, (state v).halted = false)
    (f : Program.Global G (Memory Core) → ℝ) :
    (execute body).expect G state f =
      body.expect G (fun v => (state v).core)
        (fun result => f (fun v => {state v with core := result v})) := by
  rw [execute,Program.expect_focus]
  have hinput : (fun v => ((state v).halted,(state v).core)) =
      fun v => (false,(state v).core) := by funext v; rw [hactive v]
  rw [hinput,Program.expect_freeze_active]

theorem expect_attempt_active {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Program.Global G (Memory Core)) (hactive : ∀ v, (state v).halted = false)
    (f : Program.Global G (Memory Core) → ℝ) :
    (attempt body success charge).expect G state f =
      body.expect G (fun v => (state v).core) (fun result => f (fun v =>
        { core := result v
          halted := success (Program.view G v) (result v)
          elapsed := (state v).elapsed+charge
          attempts := (state v).attempts+1 })) := by
  rw [attempt,Program.expect_seq,expect_execute_active G _ state hactive,expect_padded]
  apply congrArg (body.expect G (fun v => (state v).core))
  funext result
  simp only [finish,Program.expect,Program.law,Distribution.expect_pure,Program.eval_local,
    hactive,Bool.false_eq_true,if_false]

def loop {Core : View Id → Type u} (bodies : ℕ → Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ → ℕ) :
    ℕ → Program Id (Memory Core) (Memory Core)
  | 0 => .local (fun _ memory => memory)
  | t+1 => (loop bodies success charge t).seq (attempt (bodies t) success (charge t))

theorem loop_rounds {Core : View Id → Type u} (bodies : ℕ → Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ → ℕ) (t : ℕ)
    (hcharge : ∀ j < t, (bodies j).rounds ≤ charge j) :
    (loop bodies success charge t).rounds = ∑ j ∈ Finset.range t, charge j := by
  induction t with
  | zero => simp only [loop,Program.rounds,Finset.range_zero,Finset.sum_empty]
  | succ t ih =>
      simp only [loop,Program.rounds,Finset.sum_range_succ]
      rw [ih (fun j hj => hcharge j (by omega)),attempt_rounds _ _ _ (hcharge t (by omega))]

theorem loop_bits {Core : View Id → Type u} (bodies : ℕ → Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ → ℕ) (t bound : ℕ)
    (hbits : ∀ j < t, (bodies j).maxBits ≤ bound) :
    (loop bodies success charge t).maxBits ≤ bound := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
      apply max_le
      · exact ih (fun j hj => hbits j (by omega))
      · rw [attempt_bits]
        exact hbits t (by omega)

theorem eval_execute_halted_at {Core : View Id → Type u} (body : Program Id Core Core)
    (state : Program.Global G (Memory Core)) (v : Id) (hhalted : (state v).halted = true)
    (choices : (execute body).Choices) : (execute body).eval G state choices v = state v := by
  simp only [execute,Program.eval_focus]
  rw [Program.eval_freeze_halted_at G body _ v hhalted]

theorem eval_attempt_halted_at {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Program.Global G (Memory Core)) (v : Id) (hhalted : (state v).halted = true)
    (choices : (attempt body success charge).Choices) :
    (attempt body success charge).eval G state choices v = state v := by
  change (if ((execute (padded body charge)).eval G state choices.1 v).halted then
    (execute (padded body charge)).eval G state choices.1 v else _) = _
  rw [eval_execute_halted_at G _ state v hhalted]
  simp only [hhalted,if_true]

theorem attempt_elapsed {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Program.Global G (Memory Core)) (choices : (attempt body success charge).Choices) (v : Id) :
    ((attempt body success charge).eval G state choices v).elapsed =
      if (state v).halted then (state v).elapsed else (state v).elapsed+charge := by
  simp only [attempt,Program.eval_seq,finish,Program.eval_local,execute,Program.eval_focus]
  split_ifs <;> rfl

theorem attempt_count {Core : View Id → Type u} (body : Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Program.Global G (Memory Core)) (choices : (attempt body success charge).Choices) (v : Id) :
    ((attempt body success charge).eval G state choices v).attempts =
      if (state v).halted then (state v).attempts else (state v).attempts+1 := by
  simp only [attempt,Program.eval_seq,finish,Program.eval_local,execute,Program.eval_focus]
  split_ifs <;> rfl

theorem loop_halted_at {Core : View Id → Type u} (bodies : ℕ → Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ → ℕ) (t : ℕ)
    (state : Program.Global G (Memory Core)) (v : Id) (hhalted : (state v).halted = true)
    (choices : (loop bodies success charge t).Choices) :
    (loop bodies success charge t).eval G state choices v = state v := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (attempt (bodies t) success (charge t)).eval G
        ((loop bodies success charge t).eval G state choices.1) choices.2 v = state v
      rw [eval_attempt_halted_at G _ success _ _ v (by rw [ih]; exact hhalted),ih]

theorem loop_elapsed_le {Core : View Id → Type u} (bodies : ℕ → Program Id Core Core)
    (success : ∀ view, Core view → Bool) (charge : ℕ → ℕ) (t : ℕ)
    (state : Program.Global G (Memory Core)) (choices : (loop bodies success charge t).Choices) (v : Id) :
    ((loop bodies success charge t).eval G state choices v).elapsed ≤
      (state v).elapsed+∑ j ∈ Finset.range t, charge j := by
  induction t with
  | zero => simp only [loop,Program.eval_local,Finset.range_zero,Finset.sum_empty,Nat.add_zero,le_refl]
  | succ t ih =>
      change ((attempt (bodies t) success (charge t)).eval G
        ((loop bodies success charge t).eval G state choices.1) choices.2 v).elapsed ≤ _
      rw [attempt_elapsed,Finset.sum_range_succ]
      have hprev := ih choices.1
      split_ifs <;> omega

end Congest.ControlLoop
