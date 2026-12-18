import Congest.NetworkRefinement

/-! Preserve unrelated local memory while executing a typed subprogram. -/

namespace Congest.NetworkProgram.Program

universe u
variable {Id : Type u} [Fintype Id] [DecidableEq Id]

def frame (E : View Id → Type u) {S T : View Id → Type u} :
    Program Id S T → Program Id (fun view => E view × S view) (fun view => E view × T view)
  | .local update => .local (fun view memory => (memory.1, update view memory.2))
  | .exchange Message bits encode round =>
      .exchange Message bits encode
        { send := fun view memory port => round.send view memory.2 port
          update := fun view memory inbox => (memory.1, round.update view memory.2 inbox) }
  | .draw Coin finite random =>
      .draw Coin finite
        { law := fun view memory => random.law view memory.2
          update := fun view memory coin => (memory.1, random.update view memory.2 coin) }
  | .seq first second => (frame E first).seq (frame E second)

def unframeChoices (E : View Id → Type u) {S T : View Id → Type u} (program : Program Id S T) :
    (frame E program).Choices → program.Choices :=
  match program with
  | .local _ => fun _ => PUnit.unit
  | .exchange _ _ _ _ => fun _ => PUnit.unit
  | .draw _ _ _ => fun coins => coins
  | .seq first second => fun choices =>
      ⟨unframeChoices E first choices.1, unframeChoices E second choices.2⟩

def frameChoices (E : View Id → Type u) {S T : View Id → Type u} (program : Program Id S T) :
    program.Choices → (frame E program).Choices :=
  match program with
  | .local _ => fun _ => PUnit.unit
  | .exchange _ _ _ _ => fun _ => PUnit.unit
  | .draw _ _ _ => fun coins => coins
  | .seq first second => fun choices =>
      ⟨frameChoices E first choices.1, frameChoices E second choices.2⟩

@[simp] theorem unframe_frameChoices (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) (choices : program.Choices) :
    unframeChoices E program (frameChoices E program choices) = choices := by
  induction program with
  | «local» update => cases choices; rfl
  | exchange Message bits encode round => cases choices; rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      cases choices
      simp only [unframeChoices,frameChoices,ihfirst,ihsecond]

theorem eval_frame (G : SimpleGraph Id) [DecidableRel G.Adj]
    (E : View Id → Type u) {S T : View Id → Type u} (program : Program Id S T)
    (extra : Global G E) (state : Global G S) (choices : (frame E program).Choices) :
    (frame E program).eval G (fun v => (extra v, state v)) choices =
      fun v => (extra v, program.eval G state (unframeChoices E program choices) v) := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      simp only [frame, eval_seq, ihfirst, ihsecond, unframeChoices]

theorem frame_rounds (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) : (frame E program).rounds = program.rounds := by
  induction program <;> simp_all only [frame, rounds]

theorem frame_bits (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) : (frame E program).maxBits = program.maxBits := by
  induction program <;> simp_all only [frame, maxBits]

theorem expect_frame (G : SimpleGraph Id) [DecidableRel G.Adj]
    (E : View Id → Type u) {S T : View Id → Type u} (program : Program Id S T)
    (extra : Global G E) (state : Global G S)
    (f : Global G (fun view => E view × T view) → ℝ) :
    (frame E program).expect G (fun v => (extra v, state v)) f =
      program.expect G state (fun result => f (fun v => (extra v, result v))) := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      simp only [frame, expect_seq]
      rw [ihfirst]
      apply congrArg ((first.law G state).expect)
      funext choices
      exact ihsecond (first.eval G state choices) f

/-- Run a subprogram on a selected component while keeping the original
local frame for its final update. All getters/setters are local functions. -/
def focus {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) : Program Id M M :=
  (Program.local (fun view (memory : M view) => (memory, get view memory))).seq
    ((frame M program).seq
      (Program.local (fun view (memory : M view × T view) => put view memory.1 memory.2)))

theorem focus_rounds {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) : (focus get put program).rounds = program.rounds := by
  simp [focus, rounds, frame_rounds]

theorem focus_bits {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) : (focus get put program).maxBits = program.maxBits := by
  simp [focus, maxBits, frame_bits]

theorem eval_focus (G : SimpleGraph Id) [DecidableRel G.Adj]
    {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (state : Global G M)
    (choices : (focus get put program).Choices) :
    (focus get put program).eval G state choices =
      fun v => put (view G v) (state v)
        (program.eval G (fun u => get (view G u) (state u))
          (unframeChoices M program choices.2.1) v) := by
  simp only [focus, eval_seq, eval_local, eval_frame]

theorem expect_focus (G : SimpleGraph Id) [DecidableRel G.Adj]
    {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (state : Global G M) (f : Global G M → ℝ) :
    (focus get put program).expect G state f =
      program.expect G (fun v => get (view G v) (state v))
        (fun result => f (fun v => put (view G v) (state v) (result v))) := by
  simp only [focus, expect_seq]
  simp only [expect, law, Sampling.Distribution.expect_pure, eval_local]
  change (frame M program).expect G (fun v => (state v, get (view G v) (state v)))
    (fun middle => f (fun v => put (view G v) (middle v).1 (middle v).2)) = _
  exact expect_frame G M program state _ _

end Congest.NetworkProgram.Program
