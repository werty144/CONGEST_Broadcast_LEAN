import Congest.ProgramFrame

/-! Exact choice weights for locally framed and focused subprograms. -/

namespace Congest.FocusProbability

open NetworkProgram NetworkProgram.Program Sampling

universe u
variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem frame_weight (Extra : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) (extra : Global G Extra) (state : Global G S)
    (choices : (frame Extra program).Choices) :
    ((frame Extra program).law G (fun v => (extra v,state v))).weight choices =
      (program.law G state).weight (unframeChoices Extra program choices) := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      change ((frame Extra first).law G (fun v => (extra v,state v))).weight choices.1 *
        ((frame Extra second).law G
          ((frame Extra first).eval G (fun v => (extra v,state v)) choices.1)).weight choices.2 =
        (first.law G state).weight (unframeChoices Extra first choices.1) *
          (second.law G (first.eval G state (unframeChoices Extra first choices.1))).weight
            (unframeChoices Extra second choices.2)
      rw [ihfirst, eval_frame, ihsecond]

theorem focus_weight {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (state : Global G M)
    (choices : (focus get put program).Choices) :
    ((focus get put program).law G state).weight choices =
      (program.law G (fun v => get (view G v) (state v))).weight
        (unframeChoices M program choices.2.1) := by
  obtain ⟨a,b,c⟩ := choices
  cases a
  cases c
  simp only [focus, law, Distribution.sigma, Distribution.pure, if_true,
    one_mul, mul_one, eval_local]
  exact frame_weight G M program state _ b

theorem positive_focus {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (state : Global G M)
    (choices : (focus get put program).Choices)
    (hpositive : 0 < ((focus get put program).law G state).weight choices) :
    0 < (program.law G (fun v => get (view G v) (state v))).weight
      (unframeChoices M program choices.2.1) := by
  rwa [focus_weight] at hpositive

end Congest.FocusProbability
