import Congest.ControlLoop

/-!
Probability estimates for the actual guarded outer program. A bound at one
qualifying attempt suffices, conditioned on any valid active input. No
independence of earlier attempts or union bound over guesses is assumed.
-/

namespace Congest.ControlProbability

open NetworkProgram ControlLoop Sampling
noncomputable section
universe u

theorem expect_mono_positive {Ω : Type*} [Fintype Ω] (μ : Distribution Ω)
    (f g : Ω → ℝ) (h : ∀ ω, 0 < μ.weight ω → f ω ≤ g ω) : μ.expect f ≤ μ.expect g := by
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : 0 < μ.weight ω
  · exact mul_le_mul_of_nonneg_left (h ω hp) (μ.nonneg ω)
  · have hz : μ.weight ω = 0 := le_antisymm (not_lt.mp hp) (μ.nonneg ω)
    simp only [hz,zero_mul,le_refl]

variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {Core : View Id → Type u}

def notDone (source : Id) (state : Program.Global G (Memory Core)) : ℝ :=
  if (state source).halted then 0 else 1

def Common (state : Program.Global G (Memory Core)) : Prop :=
  ∀ u v, (state u).halted = (state v).halted

theorem attempt_failure_le (body : Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ) (source : Id) (δ : ℝ) (hδ : 0 ≤ δ)
    (state : Program.Global G (Memory Core)) (hcommon : Common G state)
    (hfailure : (∀ v, (state v).halted = false) →
      body.expect G (fun v => (state v).core)
        (fun result => if success (Program.view G source) (result source) then 0 else 1) ≤ δ) :
    (attempt body success charge).expect G state (notDone G source) ≤ δ := by
  cases hf : (state source).halted with
  | false =>
      have ha : ∀ v, (state v).halted = false := fun v => (hcommon v source).trans hf
      rw [expect_attempt_active G body success charge state ha]
      exact hfailure ha
  | true =>
      have hh : ∀ v, (state v).halted = true := fun v => (hcommon v source).trans hf
      rw [Program.expect_deterministic G (attempt body success charge) state state
        (fun choices _ => eval_attempt_halted G body success charge state hh choices)]
      simpa only [notDone,hf,if_true] using hδ

/-- Integrate the uniform conditional bound only over positive earlier
executions. The current core may depend arbitrarily on all earlier coins. -/
theorem prefix_failure_le (earlier : Program Id (Memory Core) (Memory Core))
    (body : Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ) (source : Id) (δ : ℝ) (hδ : 0 ≤ δ)
    (state : Program.Global G (Memory Core))
    (hprefix : ∀ choices, 0 < (earlier.law G state).weight choices →
      Common G (earlier.eval G state choices) ∧
      ((∀ v, (earlier.eval G state choices v).halted = false) →
        body.expect G (fun v => (earlier.eval G state choices v).core)
          (fun result => if success (Program.view G source) (result source) then 0 else 1) ≤ δ)) :
    (earlier.seq (attempt body success charge)).expect G state (notDone G source) ≤ δ := by
  rw [Program.expect_seq]
  have h := expect_mono_positive (earlier.law G state)
    (fun choices => (attempt body success charge).expect G (earlier.eval G state choices) (notDone G source))
    (fun _ => δ) (fun choices hp => attempt_failure_le G body success charge source δ hδ
      (earlier.eval G state choices) (hprefix choices hp).1 (hprefix choices hp).2)
  exact h.trans_eq (Distribution.expect_const _ _)

theorem suffix_tail_le (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (count bound : ℕ) (source : Id)
    (state : Program.Global G (Memory Core)) (hbound : (state source).elapsed ≤ bound) :
    (loop bodies success charge count).expect G state
      (fun result => if bound < (result source).elapsed then 1 else 0) ≤ notDone G source state := by
  cases hf : (state source).halted with
  | false =>
      simp only [notDone,hf,if_false]
      calc
        _ ≤ ((loop bodies success charge count).law G state).expect (fun _ => 1) :=
          ((loop bodies success charge count).law G state).expect_mono
            (fun _ => by dsimp only; split_ifs <;> norm_num)
        _ = 1 := Distribution.expect_const _ _
  | true =>
      have heq : (fun choices => if bound <
          ((loop bodies success charge count).eval G state choices source).elapsed then (1:ℝ) else 0) =
          fun _ => 0 := by
        funext choices
        rw [loop_halted_at G bodies success charge count state source hf]
        simp only [not_lt.mpr hbound,if_false]
      simp only [notDone,hf,if_true]
      change ((loop bodies success charge count).law G state).expect _ ≤ 0
      rw [heq,Distribution.expect_const]

theorem tail_after_prefix (earlier : Program Id (Memory Core) (Memory Core))
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (count bound : ℕ) (source : Id)
    (state : Program.Global G (Memory Core))
    (hbound : ∀ choices, 0 < (earlier.law G state).weight choices →
      (earlier.eval G state choices source).elapsed ≤ bound) :
    (earlier.seq (loop bodies success charge count)).expect G state
      (fun result => if bound < (result source).elapsed then 1 else 0) ≤
      earlier.expect G state (notDone G source) := by
  rw [Program.expect_seq]
  apply expect_mono_positive
  intro choices hp
  exact suffix_tail_le G bodies success charge count bound source
    (earlier.eval G state choices) (hbound choices hp)

theorem expect_loop_zero (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (state : Program.Global G (Memory Core))
    (f : Program.Global G (Memory Core) → ℝ) :
    (loop bodies success charge 0).expect G state f = f state :=
  Program.expect_deterministic G _ state state (fun _ _ => rfl) f

theorem expect_loop_split (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (n m : ℕ) (state : Program.Global G (Memory Core))
    (f : Program.Global G (Memory Core) → ℝ) :
    (loop bodies success charge (n+m)).expect G state f =
      (loop bodies success charge n).expect G state (fun middle =>
        (loop (fun j => bodies (n+j)) success (fun j => charge (n+j)) m).expect G middle f) := by
  induction m generalizing f with
  | zero => simp only [Nat.add_zero,expect_loop_zero]
  | succ m ih =>
      rw [Nat.add_succ,loop,Program.expect_seq,ih]
      simp only [loop,Program.expect_seq]

/-- The real program's tail is controlled by the one qualifying attempt.
The bound on the earlier elapsed counter is a deterministic sum of charges. -/
theorem loop_runtime_tail (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total j bound : ℕ) (hj : j < total) (source : Id)
    (δ : ℝ) (hδ : 0 ≤ δ) (state : Program.Global G (Memory Core))
    (hbound : (state source).elapsed+∑ i ∈ Finset.range (j+1), charge i ≤ bound)
    (hgood : ∀ choices, 0 < ((loop bodies success charge j).law G state).weight choices →
      Common G ((loop bodies success charge j).eval G state choices) ∧
      ((∀ v, ((loop bodies success charge j).eval G state choices v).halted = false) →
        (bodies j).expect G (fun v => ((loop bodies success charge j).eval G state choices v).core)
          (fun result => if success (Program.view G source) (result source) then 0 else 1) ≤ δ)) :
    (loop bodies success charge total).expect G state
      (fun result => if bound < (result source).elapsed then 1 else 0) ≤ δ := by
  have hsplit : total = (j+1)+(total-(j+1)) := by omega
  rw [hsplit,expect_loop_split]
  calc
    _ ≤ (loop bodies success charge (j+1)).expect G state (notDone G source) := by
      have hh := tail_after_prefix G (loop bodies success charge (j+1))
        (fun i => bodies (j+1+i)) success (fun i => charge (j+1+i))
        (total-(j+1)) bound source state (fun choices _hp =>
          (loop_elapsed_le G bodies success charge (j+1) state choices source).trans hbound)
      simpa only [Program.expect_seq] using hh
    _ ≤ δ := prefix_failure_le G (loop bodies success charge j) (bodies j) success
      (charge j) source δ hδ state hgood

end
end Congest.ControlProbability
