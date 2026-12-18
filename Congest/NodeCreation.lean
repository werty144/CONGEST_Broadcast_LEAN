import Congest.NodeFlow

/-! Local rational Bernoulli creation, and its exact initial-token law. -/

namespace Congest.NodeFlow

open Sampling
open NetworkMatrix ComputableGraph ComputableSteps ComputableProtocol
universe u

/-- Total local code; the clamp is inactive on the certified optimizer output. -/
def LocalFlow.creationProbability {n : ℕ} {Port : Type u} (f : LocalFlow n Port) (r : ℕ) : ℚ :=
  min 1 (value n f.injection / (r : ℚ))

theorem LocalFlow.creationProbability_nonneg {n : ℕ} {Port : Type u} (f : LocalFlow n Port) (r : ℕ) :
    0 ≤ f.creationProbability r := by
  apply le_min (by norm_num)
  exact div_nonneg (value_nonneg n f.injection) (Nat.cast_nonneg r)

theorem LocalFlow.creationProbability_le_one {n : ℕ} {Port : Type u} (f : LocalFlow n Port) (r : ℕ) :
    f.creationProbability r ≤ 1 := min_le_left _ _

noncomputable def LocalFlow.creationLaw {n : ℕ} {Port : Type u} (f : LocalFlow n Port) (r : ℕ) :
    Distribution Bool :=
  Distribution.bernoulli (f.creationProbability r)
    (by exact_mod_cast f.creationProbability_nonneg r)
    (by exact_mod_cast f.creationProbability_le_one r)

theorem LocalFlow.creationProbability_eq {n : ℕ} {Port : Type u} (f : LocalFlow n Port)
    (r : ℕ) (hr : 0 < r) (hbound : value n f.injection ≤ (r : ℚ)) :
    f.creationProbability r = value n f.injection / (r : ℚ) := by
  exact min_eq_right ((div_le_one (by exact_mod_cast hr)).mpr hbound)

@[simp] theorem LocalFlow.creationLaw_true {n : ℕ} {Port : Type u} (f : LocalFlow n Port) (r : ℕ) :
    (f.creationLaw r).weight true = f.creationProbability r := rfl

@[simp] theorem LocalFlow.creationLaw_false {n : ℕ} {Port : Type u} (f : LocalFlow n Port) (r : ℕ) :
    (f.creationLaw r).weight false = 1 - (f.creationProbability r : ℝ) := rfl

variable {V : Type*} [Fintype V] [DecidableEq V] (blue : Set V)
variable [DecidablePred (fun v => v ∈ blue)]

/-- A local creation coin has precisely the labelled initial-token law after
forgetting labels, whenever its rational probability equals the specified p. -/
theorem creationLaw_initialToken {n : ℕ} {Port : Type*} (frame : LocalFlow n Port) (r : ℕ)
    (v : Row blue) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (heq : (frame.creationProbability r : ℝ) = p) :
    ((frame.creationLaw r).map (fun b => if b then some v.val else none)) =
      ((Flow.Exits.initialToken (B := FlowBridge.Blue blue) v p hp hp').map (physicalState blue)) := by
  apply LocalRandomness.distribution_eq_of_expect
  intro f
  simp only [Distribution.expect_map]
  simp [LocalFlow.creationLaw, Distribution.expect, Distribution.bernoulli,
    Flow.Exits.initialToken, Fintype.sum_sum_type, Fintype.sum_option, physicalState, heq]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (red : Set V)
variable [DecidablePred (fun v => v ∈ red)] (P : NetProblem G red blue)

theorem fullFlow_creationProbability (x : Variable G red blue → Index P.n) (v : Row blue)
    (r : ℕ) (hr : 0 < r) (hbound : (actualFlow G red blue P x).injection v ≤ r) :
    ((fullFlow G red blue P x v.val).creationProbability r : ℝ) =
      (actualFlow G red blue P x).injection v / r := by
  have hreal : (value P.n (fullFlow G red blue P x v.val).injection : ℝ) ≤ (r : ℝ) := by
    rw [fullFlow_injection]
    exact hbound
  have hrat : value P.n (fullFlow G red blue P x v.val).injection ≤ (r : ℚ) := by
    exact_mod_cast hreal
  rw [LocalFlow.creationProbability_eq _ r hr hrat]
  push_cast
  rw [fullFlow_injection]

theorem fullFlow_creationLaw (x : Variable G red blue → Index P.n) (v : Row blue)
    (r : ℕ) (hr : 0 < r) (hbound : (actualFlow G red blue P x).injection v ≤ r) :
    (((fullFlow G red blue P x v.val).creationLaw r).map (fun b => if b then some v.val else none)) =
      ((Flow.Exits.initialToken (B := FlowBridge.Blue blue) v
        ((actualFlow G red blue P x).injection v / r)
        (div_nonneg ((actualFlow G red blue P x).injection_nonneg v) (by positivity))
        ((div_le_one (by exact_mod_cast hr)).mpr hbound)).map (physicalState blue)) :=
  creationLaw_initialToken blue _ r v _ _ _ (fullFlow_creationProbability blue G red P x v r hr hbound)

theorem optimizer_injection_bound (r H : ℕ) (hH : 0 < H) (hU : P.U = upperQ G red blue r)
    (v : Row blue) :
    value P.n (fullFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) v.val).injection ≤
      (r : ℚ) := by
  by_cases hv : v.val ∈ red
  · simp only [fullFlow, ownFlow, hv, ↓reduceDIte, value_index_optimizer G red blue P H hH]
    have h := (ComputableSteps.optimize_feasible P H hH (.inr ⟨v.val, hv⟩)).2
    simpa only [hU, upperQ] using h
  · simp [fullFlow, ownFlow, hv, value_zero]

theorem optimizer_creationProbability (r H : ℕ) (hr : 0 < r) (hH : 0 < H)
    (hU : P.U = upperQ G red blue r) (v : Row blue) :
    (fullFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) v.val).creationProbability r =
      value P.n (fullFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) v.val).injection / r :=
  LocalFlow.creationProbability_eq _ r hr (optimizer_injection_bound blue G red P r H hH hU v)

end Congest.NodeFlow
