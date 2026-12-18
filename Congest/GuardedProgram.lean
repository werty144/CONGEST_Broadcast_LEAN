import Congest.ProgramFrame

/-!
Local halting guards for the concrete program language. The guard suppresses
all outgoing messages at a halted node and preserves the halt flag. An
enclosing snapshot restores the complete observable memory after a halted
block, including payload buffers. Active blocks have exactly their original
execution and probability law.
-/

namespace Congest.NetworkProgram.Program

universe u
variable {Id : Type u} [Fintype Id] [DecidableEq Id]

def guarded {S T : View Id → Type u} :
    Program Id S T → Program Id (fun v => Bool × S v) (fun v => Bool × T v)
  | .local update => .local (fun view memory => (memory.1,update view memory.2))
  | .exchange Message bits encode round =>
      .exchange Message bits encode
        { send := fun view memory port => if memory.1 then none else round.send view memory.2 port
          update := fun view memory inbox => (memory.1,round.update view memory.2 inbox) }
  | .draw Coin finite random =>
      .draw Coin finite
        { law := fun view memory => random.law view memory.2
          update := fun view memory coin => (memory.1,random.update view memory.2 coin) }
  | .seq first second => (guarded first).seq (guarded second)

def unguardChoices {S T : View Id → Type u} (program : Program Id S T) :
    (guarded program).Choices → program.Choices :=
  match program with
  | .local _ => fun _ => PUnit.unit
  | .exchange _ _ _ _ => fun _ => PUnit.unit
  | .draw _ _ _ => fun coins => coins
  | .seq first second => fun choices =>
      ⟨unguardChoices first choices.1,unguardChoices second choices.2⟩

theorem guarded_rounds {S T : View Id → Type u} (program : Program Id S T) :
    (guarded program).rounds = program.rounds := by
  induction program <;> simp_all only [guarded,rounds]

theorem guarded_bits {S T : View Id → Type u} (program : Program Id S T) :
    (guarded program).maxBits = program.maxBits := by
  induction program <;> simp_all only [guarded,maxBits]

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem guarded_flag {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G (fun v => Bool × S v)) (choices : (guarded program).Choices) (v : Id) :
    ((guarded program).eval G state choices v).1 = (state v).1 := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      simp only [guarded,eval_seq,ihsecond,ihfirst]

theorem eval_guarded_active {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (choices : (guarded program).Choices) :
    (guarded program).eval G (fun v => (false,state v)) choices =
      fun v => (false,program.eval G state (unguardChoices program choices) v) := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      simp only [guarded,eval_seq,ihfirst,ihsecond,unguardChoices]

theorem expect_guarded_active {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (f : Global G (fun view => Bool × T view) → ℝ) :
    (guarded program).expect G (fun v => (false,state v)) f =
      program.expect G state (fun result => f (fun v => (false,result v))) := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      simp only [guarded,expect_seq]
      rw [ihfirst]
      apply congrArg ((first.law G state).expect)
      funext choices
      exact ihsecond (first.eval G state choices) f

theorem guarded_silent {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G (fun v => Bool × S v)) (hhalted : ∀ v, (state v).1 = true)
    (choices : (guarded program).Choices) :
    ∀ entry ∈ (guarded program).transcript G state choices, ∀ edge, entry.2 edge = none := by
  induction program with
  | «local» update => simp [guarded,transcript]
  | exchange Message bits encode round =>
      intro entry hentry edge
      simp only [guarded,transcript,List.mem_singleton] at hentry
      subst entry
      simp only [hhalted,if_true,Option.map_none]
  | draw Coin finite random => simp [guarded,transcript]
  | seq first second ihfirst ihsecond =>
      intro entry hentry edge
      rcases List.mem_append.mp hentry with hmem | hmem
      · exact ihfirst state hhalted choices.1 entry hmem edge
      · exact ihsecond _ (fun v => (guarded_flag G first state choices.1 v).trans (hhalted v))
          choices.2 entry hmem edge

/-- A same-state guarded block additionally restores the whole original
node memory if that node was already halted. -/
def freeze {S : View Id → Type u} (program : Program Id S S) :
    Program Id (fun v => Bool × S v) (fun v => Bool × S v) :=
  focus (fun _ memory => memory)
    (fun _ original result => if original.1 then original else result) (guarded program)

theorem freeze_rounds {S : View Id → Type u} (program : Program Id S S) :
    (freeze program).rounds = program.rounds := by rw [freeze,focus_rounds,guarded_rounds]

theorem freeze_bits {S : View Id → Type u} (program : Program Id S S) :
    (freeze program).maxBits = program.maxBits := by rw [freeze,focus_bits,guarded_bits]

theorem eval_freeze_halted {S : View Id → Type u} (program : Program Id S S)
    (state : Global G (fun v => Bool × S v)) (hhalted : ∀ v, (state v).1 = true)
    (choices : (freeze program).Choices) : (freeze program).eval G state choices = state := by
  simp only [freeze,eval_focus]
  funext v
  simp only [hhalted,if_true]

theorem eval_freeze_halted_at {S : View Id → Type u} (program : Program Id S S)
    (state : Global G (fun v => Bool × S v)) (v : Id) (hhalted : (state v).1 = true)
    (choices : (freeze program).Choices) : (freeze program).eval G state choices v = state v := by
  simp only [freeze,eval_focus,hhalted,if_true]

def unfreezeChoices {S : View Id → Type u} (program : Program Id S S)
    (choices : (freeze program).Choices) : program.Choices :=
  unguardChoices program (unframeChoices (fun v => Bool × S v) (guarded program) choices.2.1)

theorem eval_freeze_active {S : View Id → Type u} (program : Program Id S S)
    (state : Global G S) (choices : (freeze program).Choices) :
    (freeze program).eval G (fun v => (false,state v)) choices =
      fun v => (false,program.eval G state (unfreezeChoices program choices) v) := by
  simp only [freeze,eval_focus,eval_guarded_active,unfreezeChoices,Bool.false_eq_true,if_false]

theorem expect_freeze_active {S : View Id → Type u} (program : Program Id S S)
    (state : Global G S) (f : Global G (fun v => Bool × S v) → ℝ) :
    (freeze program).expect G (fun v => (false,state v)) f =
      program.expect G state (fun result => f (fun v => (false,result v))) := by
  rw [freeze,expect_focus]
  simp only [Bool.false_eq_true,if_false]
  exact expect_guarded_active G program state f

end Congest.NetworkProgram.Program
