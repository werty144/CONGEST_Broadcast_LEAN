import Congest.StateTransport
import Congest.ProgramFrame

/-! Exact choice laws through graph-free memory framing and focusing. -/

namespace Congest.NetworkProgram.Program

open Sampling LocalRandomness
noncomputable section
universe u
variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem frameChoices_unframe (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) (choices : (frame E program).Choices) :
    frameChoices E program (unframeChoices E program choices) = choices := by
  induction program with
  | «local» update => cases choices; rfl
  | exchange Message bits encode round => cases choices; rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      cases choices
      simp only [unframeChoices,frameChoices,ihfirst,ihsecond]

def framedChoiceEquiv (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) : (frame E program).Choices ≃ program.Choices where
  toFun := unframeChoices E program
  invFun := frameChoices E program
  left_inv := frameChoices_unframe E program
  right_inv := unframe_frameChoices E program

theorem frame_weight (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) (extra : Global G E) (state : Global G S)
    (choices : (frame E program).Choices) :
    ((frame E program).law G (fun v => (extra v,state v))).weight choices =
      (program.law G state).weight (unframeChoices E program choices) := by
  induction program with
  | «local» update => cases choices; rfl
  | exchange Message bits encode round => cases choices; rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      change ((frame E first).law G (fun v => (extra v,state v))).weight choices.1 *
        ((frame E second).law G ((frame E first).eval G (fun v => (extra v,state v)) choices.1)).weight choices.2 =
        (first.law G state).weight (unframeChoices E first choices.1) *
        (second.law G (first.eval G state (unframeChoices E first choices.1))).weight
          (unframeChoices E second choices.2)
      rw [ihfirst,eval_frame,ihsecond]

theorem frame_choice_law (E : View Id → Type u) {S T : View Id → Type u}
    (program : Program Id S T) (extra : Global G E) (state : Global G S) :
    ((frame E program).law G (fun v => (extra v,state v))).map (unframeChoices E program) =
      program.law G state := by
  letI : DecidableEq program.Choices := Classical.decEq _
  letI : DecidableEq (frame E program).Choices := Classical.decEq _
  apply distribution_ext
  intro choice
  have hh := StateTransport.Distribution.map_injective_weight
    ((frame E program).law G (fun v => (extra v,state v))) (unframeChoices E program)
    (framedChoiceEquiv E program).injective (frameChoices E program choice)
  rw [unframe_frameChoices,frame_weight,unframe_frameChoices] at hh
  exact hh

def focusChoices {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (choice : program.Choices) : (focus get put program).Choices :=
  ⟨PUnit.unit,⟨frameChoices M program choice,PUnit.unit⟩⟩

def unfocusChoices {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (choice : (focus get put program).Choices) : program.Choices :=
  unframeChoices M program choice.2.1

theorem unfocus_focusChoices {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (choice : program.Choices) :
    unfocusChoices get put program (focusChoices get put program choice) = choice :=
  unframe_frameChoices M program choice

theorem focus_unfocusChoices {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (choice : (focus get put program).Choices) :
    focusChoices get put program (unfocusChoices get put program choice) = choice := by
  rcases choice with ⟨⟨⟩,middle,⟨⟩⟩
  simp only [focusChoices,unfocusChoices,frameChoices_unframe]

def focusedChoiceEquiv {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) : (focus get put program).Choices ≃ program.Choices where
  toFun := unfocusChoices get put program
  invFun := focusChoices get put program
  left_inv := focus_unfocusChoices get put program
  right_inv := unfocus_focusChoices get put program

theorem focus_weight {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (state : Global G M) (choices : (focus get put program).Choices) :
    ((focus get put program).law G state).weight choices =
      (program.law G (fun v => get (view G v) (state v))).weight
        (unfocusChoices get put program choices) := by
  rcases choices with ⟨⟨⟩,middle,⟨⟩⟩
  simp only [focus,law,Distribution.sigma,Distribution.pure,if_true,one_mul,mul_one,
    eval_local,unfocusChoices]
  exact frame_weight G M program state (fun v => get (view G v) (state v)) middle

theorem focus_choice_law {M S T : View Id → Type u}
    (get : ∀ view, M view → S view) (put : ∀ view, M view → T view → M view)
    (program : Program Id S T) (state : Global G M) :
    ((focus get put program).law G state).map (unfocusChoices get put program) =
      program.law G (fun v => get (view G v) (state v)) := by
  letI : DecidableEq program.Choices := Classical.decEq _
  letI : DecidableEq (focus get put program).Choices := Classical.decEq _
  apply distribution_ext
  intro choice
  have hh := StateTransport.Distribution.map_injective_weight
    ((focus get put program).law G state) (unfocusChoices get put program)
    (focusedChoiceEquiv get put program).injective (focusChoices get put program choice)
  rw [unfocus_focusChoices,focus_weight,unfocus_focusChoices] at hh
  exact hh

theorem choice_expect_seq {S M T : View Id → Type u}
    (first : Program Id S M) (second : Program Id M T) (state : Global G S)
    (f : first.Choices → second.Choices → ℝ) :
    ((first.seq second).law G state).expect (fun choices => f choices.1 choices.2) =
      (first.law G state).expect (fun before =>
        (second.law G (first.eval G state before)).expect (f before)) :=
  Distribution.expect_sigma _ _ _

theorem choice_ignore_seq_right {S M T : View Id → Type u}
    (first : Program Id S M) (second : Program Id M T) (state : Global G S)
    (f : first.Choices → ℝ) :
    ((first.seq second).law G state).expect (fun choices => f choices.1) =
      (first.law G state).expect f := by
  change (((first.law G state).sigma (fun before => second.law G (first.eval G state before))).expect
    (fun choices => f choices.1)) = _
  rw [Distribution.expect_sigma]
  simp only [Distribution.expect_const]

end
end Congest.NetworkProgram.Program
