import Congest.NetworkProgram

/-!
# Independent local choices and independent token kernels

At a fixed time each token has exactly one owning node. Nodes draw their
resident-token choices independently, and choices at distinct tokens within
a node are also independent. Regrouping this finite product gives exactly
the token-indexed kernel used by the trajectory analysis.
-/

namespace Congest.LocalRandomness

open Sampling
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

variable {I V Ω : Type*} [Fintype I] [DecidableEq I]
variable [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

theorem prod_subtype_as_ite (p : I → Prop) [DecidablePred p] (f : I → ℝ) :
    (∏ i : {i // p i}, f i) = ∏ i, if p i then f i else 1 := by
  rw [← Finset.prod_subtype (Finset.univ.filter p) (by simp) f, Finset.prod_filter]

theorem independent_subtype_product (μ : I → Distribution Ω) (p : I → Prop) [DecidablePred p]
    (f : I → Ω → ℝ) :
    (Distribution.independent μ).expect (fun samples => ∏ i : {i // p i}, f i (samples i)) =
      ∏ i : {i // p i}, (μ i).expect (f i) := by
  have hleft (samples : I → Ω) := prod_subtype_as_ite p (fun i => f i (samples i))
  rw [funext hleft, prod_subtype_as_ite p (fun i => (μ i).expect (f i))]
  rw [Distribution.expect_independent_product μ (fun i x => if p i then f i x else 1)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : p i
  · simp only [hi, if_true]
  · simp only [hi, if_false, Distribution.expect_const]

def nodeLaw (ν : V → I → Distribution Ω) : Distribution (V → I → Ω) :=
  Distribution.independent (fun v => Distribution.independent (ν v))

def selected (owner : I → V) (samples : V → I → Ω) : I → Ω :=
  fun i => samples (owner i) i

theorem local_product (ν : V → I → Distribution Ω) (owner : I → V) (f : I → Ω → ℝ) :
    (nodeLaw ν).expect (fun samples => ∏ i, f i (selected owner samples i)) =
      ∏ i, (ν (owner i) i).expect (f i) := by
  have hgroup (samples : V → I → Ω) :
      (∏ i, f i (selected owner samples i)) =
        ∏ v, ∏ i : {i // owner i = v}, f i (samples v i) := by
    rw [← Fintype.prod_fiberwise owner (fun i => f i (selected owner samples i))]
    apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro i _
    simp only [selected, i.property]
  simp_rw [hgroup]
  rw [nodeLaw, Distribution.expect_independent_product
    (fun v => Distribution.independent (ν v))
    (fun v samples => ∏ i : {i // owner i = v}, f i (samples i))]
  have hlocal (v : V) :
      (Distribution.independent (ν v)).expect
        (fun samples => ∏ i : {i // owner i = v}, f i (samples i)) =
      ∏ i : {i // owner i = v}, (ν v i).expect (f i) :=
    independent_subtype_product (ν v) (fun i => owner i = v) f
  simp_rw [hlocal]
  have hgroup' :
      (∏ v, ∏ i : {i // owner i = v}, (ν v i).expect (f i)) =
        ∏ v, ∏ i : {i // owner i = v}, (ν (owner i) i).expect (f i) := by
    apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro i _
    simp only [i.property]
  rw [hgroup']
  exact Fintype.prod_fiberwise owner (fun i => (ν (owner i) i).expect (f i))

theorem function_indicator (x y : I → Ω) :
    (if x = y then (1 : ℝ) else 0) = ∏ i, if x i = y i then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  · have he : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := he
    simp only [h, if_false]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem selected_weight (ν : V → I → Distribution Ω) (owner : I → V) (outcome : I → Ω) :
    ((nodeLaw ν).map (selected owner)).weight outcome =
      (Distribution.independent (fun i => ν (owner i) i)).weight outcome := by
  rw [← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
  simp_rw [function_indicator]
  rw [local_product ν owner (fun i x => if x = outcome i then (1 : ℝ) else 0)]
  simp only [Distribution.expect_indicator_eq_weight, Distribution.independent]

theorem distribution_ext {A : Type*} [Fintype A] (μ ν : Distribution A)
    (h : ∀ a, μ.weight a = ν.weight a) : μ = ν := by
  cases μ with
  | mk μ hm ht =>
    cases ν with
    | mk ν hn hu =>
      have heq : μ = ν := funext h
      cases heq
      rfl

/-- The complete joint law, not only its first moments, agrees with the
independent token transition law. Unused node/token random coordinates do
not affect the result. -/
theorem selected_law (ν : V → I → Distribution Ω) (owner : I → V) :
    (nodeLaw ν).map (selected owner) =
      Distribution.independent (fun i => ν (owner i) i) :=
  distribution_ext _ _ (selected_weight ν owner)

theorem selected_expect (ν : V → I → Distribution Ω) (owner : I → V) (f : (I → Ω) → ℝ) :
    (nodeLaw ν).expect (fun samples => f (selected owner samples)) =
      (Distribution.independent (fun i => ν (owner i) i)).expect f := by
  rw [← Distribution.expect_map, selected_law]

def optionalSelected (owner : I → Option V) (default : I → Ω) (samples : V → I → Ω) : I → Ω :=
  fun i => match owner i with
    | none => default i
    | some v => samples v i

def optionalKernel (ν : V → I → Distribution Ω) (owner : I → Option V) (default : I → Ω)
    (i : I) : Distribution Ω :=
  match owner i with
  | none => Distribution.pure (default i)
  | some v => ν v i

theorem optional_product (ν : V → I → Distribution Ω) (owner : I → Option V)
    (default : I → Ω) (f : I → Ω → ℝ) :
    (nodeLaw ν).expect (fun samples => ∏ i, f i (optionalSelected owner default samples i)) =
      ∏ i, (optionalKernel ν owner default i).expect (f i) := by
  have hgroup (samples : V → I → Ω) :
      (∏ i, f i (optionalSelected owner default samples i)) =
        (∏ i : {i // owner i = none}, f i (default i)) *
          ∏ v, ∏ i : {i // owner i = some v}, f i (samples v i) := by
    rw [← Fintype.prod_fiberwise owner
      (fun i => f i (optionalSelected owner default samples i)), Fintype.prod_option]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      simp only [optionalSelected, i.property]
    · apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      intro i _
      simp only [optionalSelected, i.property]
  simp_rw [hgroup]
  rw [Distribution.expect_mul, nodeLaw, Distribution.expect_independent_product
    (fun v => Distribution.independent (ν v))
    (fun v samples => ∏ i : {i // owner i = some v}, f i (samples i))]
  have hlocal (v : V) :
      (Distribution.independent (ν v)).expect
        (fun samples => ∏ i : {i // owner i = some v}, f i (samples i)) =
      ∏ i : {i // owner i = some v}, (ν v i).expect (f i) :=
    independent_subtype_product (ν v) (fun i => owner i = some v) f
  simp_rw [hlocal]
  rw [← Fintype.prod_fiberwise owner (fun i => (optionalKernel ν owner default i).expect (f i)),
    Fintype.prod_option]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [optionalKernel, i.property, Distribution.expect_pure]
  · apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro i _
    simp only [optionalKernel, i.property]

theorem optional_law (ν : V → I → Distribution Ω) (owner : I → Option V) (default : I → Ω) :
    (nodeLaw ν).map (optionalSelected owner default) =
      Distribution.independent (optionalKernel ν owner default) := by
  apply distribution_ext
  intro outcome
  rw [← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
  simp_rw [function_indicator]
  rw [optional_product ν owner default (fun i x => if x = outcome i then (1 : ℝ) else 0)]
  simp only [Distribution.expect_indicator_eq_weight, Distribution.independent]

theorem optional_expect (ν : V → I → Distribution Ω) (owner : I → Option V)
    (default : I → Ω) (f : (I → Ω) → ℝ) :
    (nodeLaw ν).expect (fun samples => f (optionalSelected owner default samples)) =
      (Distribution.independent (optionalKernel ν owner default)).expect f := by
  rw [← Distribution.expect_map, optional_law]

section Monad

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem distribution_eq_of_expect (μ ν : Distribution A)
    (h : ∀ f : A → ℝ, μ.expect f = ν.expect f) : μ = ν := by
  classical
  apply distribution_ext
  intro a
  simpa only [Distribution.expect_indicator_eq_weight] using
    h (fun x => if x = a then 1 else 0)

theorem map_map (μ : Distribution A) (f : A → B) (g : B → C) :
    (μ.map f).map g = μ.map (fun x => g (f x)) := by
  apply distribution_eq_of_expect
  intro h
  simp only [Distribution.expect_map]

theorem map_bind (μ : Distribution A) (f : A → B) (K : B → Distribution C) :
    (μ.map f).bind K = μ.bind (fun x => K (f x)) := by
  apply distribution_eq_of_expect
  intro h
  simp only [Distribution.expect_bind, Distribution.expect_map]

theorem bind_map (μ : Distribution A) (K : A → Distribution B) (f : B → C) :
    (μ.bind K).map f = μ.bind (fun x => (K x).map f) := by
  apply distribution_eq_of_expect
  intro h
  simp only [Distribution.expect_bind, Distribution.expect_map]

theorem bind_assoc (μ : Distribution A) (K : A → Distribution B) (L : B → Distribution C) :
    (μ.bind K).bind L = μ.bind (fun x => (K x).bind L) := by
  apply distribution_eq_of_expect
  intro h
  simp only [Distribution.expect_bind]

theorem independent_bind (μ : I → Distribution A) (K : I → A → Distribution B) :
    (Distribution.independent μ).bind (fun state => Distribution.independent (fun i => K i (state i))) =
      Distribution.independent (fun i => (μ i).bind (K i)) := by
  apply distribution_ext
  intro outcome
  simp only [Distribution.bind, Distribution.independent, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * (K i x).weight (outcome i))).symm

theorem independent_pure (state : I → A) :
    Distribution.independent (fun i => Distribution.pure (state i)) = Distribution.pure state := by
  classical
  apply distribution_ext
  intro outcome
  simp only [Distribution.independent, Distribution.pure_weight]
  exact (function_indicator outcome state).symm

theorem independent_map (μ : I → Distribution A) (f : I → A → B) :
    (Distribution.independent μ).map (fun state i => f i (state i)) =
      Distribution.independent (fun i => (μ i).map (f i)) := by
  change (Distribution.independent μ).bind
    (fun state => Distribution.pure (fun i => f i (state i))) = _
  have hk : (fun state : I → A => Distribution.pure (fun i => f i (state i))) =
      fun state => Distribution.independent (fun i => Distribution.pure (f i (state i))) := by
    funext state
    exact (independent_pure _).symm
  rw [hk, independent_bind μ (fun i x => Distribution.pure (f i x))]
  rfl

end Monad

end
end Congest.LocalRandomness
