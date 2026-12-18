import Congest.LocalRandomness

/-! Restrict finite independent random choices to an injected set of owners,
and flatten the independent trial arrays sampled separately at each node. -/

namespace Congest.ProbabilityRestriction

open Sampling Finset
noncomputable section

variable {I V J Ω Ω' : Type*} [Fintype I] [DecidableEq I]
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
variable [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']

theorem independent_restrict_product (μ : V → Distribution Ω) (embed : I → V)
    (hinj : Function.Injective embed) (f : I → Ω → ℝ) :
    (Distribution.independent μ).expect (fun samples => ∏ i, f i (samples (embed i))) =
      ∏ i, (μ (embed i)).expect (f i) := by
  classical
  let extended : V → Ω → ℝ := Function.extend embed f (fun _ _ => 1)
  have hproduct (samples : V → Ω) :
      (∏ i, f i (samples (embed i))) = ∏ v, extended v (samples v) := by
    apply Fintype.prod_of_injective embed hinj
    · intro v hv
      simp only [extended, Function.extend_apply' f (fun _ _ => 1) v hv]
    · intro i
      simp only [extended, hinj.extend_apply]
  simp_rw [hproduct]
  rw [Distribution.expect_independent_product μ extended]
  symm
  apply Fintype.prod_of_injective embed hinj
  · intro v hv
    simp only [extended, Function.extend_apply' f (fun _ _ => 1) v hv, Distribution.expect_const]
  · intro i
    simp only [extended, hinj.extend_apply]

/-- The full joint law of selected coordinates; unused coins integrate out. -/
theorem independent_restrict (μ : V → Distribution Ω) (embed : I → V)
    (hinj : Function.Injective embed) :
    (Distribution.independent μ).map (fun samples i => samples (embed i)) =
      Distribution.independent (fun i => μ (embed i)) := by
  classical
  apply LocalRandomness.distribution_ext
  intro outcome
  rw [← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
  simp_rw [LocalRandomness.function_indicator]
  rw [independent_restrict_product μ embed hinj (fun i x => if x = outcome i then (1 : ℝ) else 0)]
  simp only [Distribution.expect_indicator_eq_weight, Distribution.independent]

theorem independent_restrict_map (μ : V → Distribution Ω) (embed : I → V)
    (hinj : Function.Injective embed) (f : I → Ω → Ω') :
    (Distribution.independent μ).map (fun samples i => f i (samples (embed i))) =
      Distribution.independent (fun i => (μ (embed i)).map (f i)) := by
  rw [← LocalRandomness.map_map (Distribution.independent μ)
    (fun samples i => samples (embed i)) (fun samples i => f i (samples i)),
    independent_restrict μ embed hinj, LocalRandomness.independent_map]

/-- Sampling a finite trial vector independently at every node is exactly
independent sampling indexed by the node/trial pairs. -/
theorem independent_uncurry (μ : V → J → Distribution Ω) :
    (Distribution.independent (fun v => Distribution.independent (μ v))).map
      (fun samples (i : V × J) => samples i.1 i.2) =
      Distribution.independent (fun i : V × J => μ i.1 i.2) := by
  classical
  apply LocalRandomness.distribution_ext
  intro outcome
  rw [← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
  simp_rw [LocalRandomness.function_indicator]
  simp only [Fintype.prod_prod_type]
  rw [Distribution.expect_independent_product
    (fun v => Distribution.independent (μ v))
    (fun v samples => ∏ j, if samples j = outcome (v,j) then (1 : ℝ) else 0)]
  have hinner (v : V) :
      (Distribution.independent (μ v)).expect (fun samples => ∏ j, if samples j = outcome (v,j) then (1 : ℝ) else 0) =
        ∏ j, (μ v j).weight (outcome (v,j)) := by
    rw [Distribution.expect_independent_product (μ v)
      (fun j x => if x = outcome (v,j) then (1 : ℝ) else 0)]
    simp only [Distribution.expect_indicator_eq_weight]
  simp only [Distribution.independent, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun v _ => hinner v)

theorem independent_restrict_trials (μ : V → J → Distribution Ω) (embed : I → V)
    (hinj : Function.Injective embed) :
    (Distribution.independent (fun v => Distribution.independent (μ v))).map
      (fun samples (i : I × J) => samples (embed i.1) i.2) =
      Distribution.independent (fun i : I × J => μ (embed i.1) i.2) := by
  rw [← LocalRandomness.map_map
    (Distribution.independent (fun v => Distribution.independent (μ v)))
    (fun samples i => samples (embed i)) (fun samples (i : I × J) => samples i.1 i.2),
    independent_restrict (fun v => Distribution.independent (μ v)) embed hinj,
    independent_uncurry]

theorem independent_restrict_trials_map (μ : V → J → Distribution Ω) (embed : I → V)
    (hinj : Function.Injective embed) (f : I × J → Ω → Ω') :
    (Distribution.independent (fun v => Distribution.independent (μ v))).map
      (fun samples (i : I × J) => f i (samples (embed i.1) i.2)) =
      Distribution.independent (fun i : I × J => (μ (embed i.1) i.2).map (f i)) := by
  rw [← LocalRandomness.map_map
    (Distribution.independent (fun v => Distribution.independent (μ v)))
    (fun samples (i : I × J) => samples (embed i.1) i.2) (fun samples i => f i (samples i)),
    independent_restrict_trials μ embed hinj, LocalRandomness.independent_map]

theorem lift_lower (μ : Distribution Ω) : (μ.map ULift.up).map ULift.down = μ := by
  apply LocalRandomness.distribution_eq_of_expect
  intro f
  simp only [Distribution.expect_map]

end
end Congest.ProbabilityRestriction
