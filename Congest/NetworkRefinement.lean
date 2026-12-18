import Congest.NetworkProgram

/-!
# Compositional correctness and probability refinement for local programs

These are semantic theorems for the concrete interpreter. Clients prove
their local primitive refinements; sequence and iteration then preserve the
invariants and finite-distribution expectations.
-/

namespace Congest.NetworkProgram.Program

open Sampling

universe u
noncomputable section

variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem expect_congr_positive {Ω : Type*} [Fintype Ω] (μ : Distribution Ω)
    (f g : Ω → ℝ) (h : ∀ ω, 0 < μ.weight ω → f ω = g ω) : μ.expect f = μ.expect g := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp : 0 < μ.weight ω
  · rw [h ω hp]
  · have hz : μ.weight ω = 0 := le_antisymm (not_lt.mp hp) (μ.nonneg ω)
    simp only [hz, zero_mul]

theorem positive_seq {S T U : View Id → Type u}
    (first : Program Id S T) (second : Program Id T U) (state : Global G S)
    (choices : (first.seq second).Choices)
    (hpositive : 0 < ((first.seq second).law G state).weight choices) :
    0 < (first.law G state).weight choices.1 ∧
      0 < (second.law G (first.eval G state choices.1)).weight choices.2 := by
  change 0 < (first.law G state).weight choices.1 *
    (second.law G (first.eval G state choices.1)).weight choices.2 at hpositive
  rcases mul_pos_iff.mp hpositive with h | h
  · exact h
  · have hn := (first.law G state).nonneg choices.1
    linarith

def Correct {S T : View Id → Type u} (program : Program Id S T)
    (pre : Global G S → Prop) (post : Global G T → Prop) : Prop :=
  ∀ state, pre state → ∀ choices, 0 < (program.law G state).weight choices →
    post (program.eval G state choices)

theorem correct_seq {S T U : View Id → Type u}
    (first : Program Id S T) (second : Program Id T U)
    (pre : Global G S → Prop) (middle : Global G T → Prop) (post : Global G U → Prop)
    (hfirst : first.Correct G pre middle) (hsecond : second.Correct G middle post) :
    (first.seq second).Correct G pre post := by
  intro state hpre choices hpositive
  obtain ⟨hp, hq⟩ := positive_seq G first second state choices hpositive
  exact hsecond _ (hfirst state hpre choices.1 hp) choices.2 hq

theorem correct_iterate {S : View Id → Type u} (body : Program Id S S)
    (invariant : Global G S → Prop) (hbody : body.Correct G invariant invariant) (n : ℕ) :
    (body.iterate n).Correct G invariant invariant := by
  induction n with
  | zero => intro state hinv choices _hp; exact hinv
  | succ n ih => exact correct_seq G (body.iterate n) body invariant invariant invariant ih hbody

theorem expect_deterministic {S T : View Id → Type u}
    (program : Program Id S T) (state : Global G S) (result : Global G T)
    (hresult : ∀ choices, 0 < (program.law G state).weight choices →
      program.eval G state choices = result) (f : Global G T → ℝ) :
    program.expect G state f = f result := by
  unfold expect
  rw [expect_congr_positive _ _ (fun _ => f result) (fun choices hp => by rw [hresult choices hp])]
  exact Distribution.expect_const _ _

/-- Exact probabilistic refinement composes with invariant preservation.
The specifications are concrete finite kernels; neither correctness nor
the target theorem is a constructor of the program language. -/
theorem refinement_seq {S T U : View Id → Type u}
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (first : Program Id S T) (second : Program Id T U)
    (pre : Global G S → Prop) (invariant : Global G T → Prop)
    (input : Global G S → A) (middle : Global G T → B) (output : Global G U → C)
    (K : A → Distribution B) (L : B → Distribution C)
    (hcorrect : first.Correct G pre invariant)
    (hfirst : ∀ state, pre state → ∀ f : B → ℝ,
      first.expect G state (fun result => f (middle result)) = (K (input state)).expect f)
    (hsecond : ∀ state, invariant state → ∀ f : C → ℝ,
      second.expect G state (fun result => f (output result)) = (L (middle state)).expect f)
    (state : Global G S) (hpre : pre state) (f : C → ℝ) :
    (first.seq second).expect G state (fun result => f (output result)) =
      ((K (input state)).bind L).expect f := by
  rw [expect_seq]
  have hreplace :
      first.expect G state (fun result => second.expect G result (fun last => f (output last))) =
        first.expect G state (fun result => (L (middle result)).expect f) := by
    apply expect_congr_positive
    intro choices hp
    exact hsecond _ (hcorrect state hpre choices hp) f
  rw [hreplace, hfirst state hpre (fun b => (L b).expect f), Distribution.expect_bind]

end
end Congest.NetworkProgram.Program
