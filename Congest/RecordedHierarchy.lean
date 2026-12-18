import Congest.HierarchyKernel

/-!
# The hierarchy law with every phase outcome retained

The augmented state stores the most recent phase input and its complete
coloring/token outcome. A trajectory therefore stores the complete random
hierarchy. Projecting to its current remaining set recovers exactly the
finite-state law proved in `HierarchyKernel`.
-/

namespace Congest.RecordedHierarchy

open Sampling HierarchyKernel

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]

theorem positive_map {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (μ : Distribution A) (f : A → B) (b : B)
    (h : 0 < (μ.map f).weight b) : ∃ a, 0 < μ.weight a ∧ f a = b := by
  change 0 < ∑ a, μ.weight a * (Distribution.pure (f a)).weight b at h
  obtain ⟨a, _ha, hp⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun a _ => mul_nonneg (μ.nonneg a) ((Distribution.pure (f a)).nonneg b))).mp h
  by_cases hab : b = f a
  · exact ⟨a, by simpa [Distribution.pure_weight, hab] using hp, hab.symm⟩
  · simp [Distribution.pure_weight, hab] at hp

variable (cfg : HierarchyKernel.Setup Vertex)

abbrev Record := Σ W : State cfg.source, cfg.Outcome W
abbrev Memory := Option (Record cfg)

instance recordFintype : Fintype (Record cfg) := by
  unfold Record
  infer_instance

instance memoryFintype : Fintype (Memory cfg) := by
  unfold Memory
  infer_instance

def current : Memory cfg → State cfg.source
  | none => cfg.initial
  | some record => cfg.next record.1 record.2

def step (_ : ℕ) (memory : Memory cfg) : Distribution (Memory cfg) :=
  (cfg.phaseConfig (current cfg memory)).law.map
    (fun outcome => some ⟨current cfg memory, outcome⟩)

abbrev History (T : ℕ) := Fin (T + 1) → Memory cfg

instance historyFintype (T : ℕ) : Fintype (History cfg T) := by
  unfold History
  infer_instance

def law (T : ℕ) : Distribution (History cfg T) :=
  (Distribution.pure none).trajectories (step cfg) T

theorem step_current (t : ℕ) (memory : Memory cfg) (f : State cfg.source → ℝ) :
    (step cfg t memory).expect (fun m => f (current cfg m)) =
      (cfg.kernel t (current cfg memory)).expect f := by
  simp only [step, Distribution.expect_map, current, HierarchyKernel.Setup.kernel,
    HierarchyKernel.Setup.transition, Distribution.expect_map]

theorem evolving_marginal (T : ℕ) (f : State cfg.source → ℝ) :
    ((Distribution.pure none).evolve (step cfg) T).expect (fun m => f (current cfg m)) =
      (cfg.law T).expect f := by
  induction T generalizing f with
  | zero => simp [HierarchyKernel.Setup.law, Distribution.evolve,
      Distribution.expect_pure, current]
  | succ T ih =>
      rw [Distribution.evolve, Distribution.expect_bind]
      simp only [step_current]
      rw [ih (fun W => (cfg.kernel T W).expect f)]
      simp only [HierarchyKernel.Setup.law, Distribution.evolve, Distribution.expect_bind]

theorem final_marginal (T : ℕ) (f : State cfg.source → ℝ) :
    (law cfg T).expect (fun history => f (current cfg (history (Fin.last T)))) =
      (cfg.law T).expect f := by
  rw [law, (Distribution.pure none).trajectory_last (step cfg) T
    (fun m => f (current cfg m))]
  exact evolving_marginal cfg T f

theorem failure_probability (hpacking : ∀ W, cfg.HasPacking W) (α : ℝ) (T : ℕ)
    (hsteps : 32 * (α + 2) * Real.log (Fintype.card Vertex : ℝ) ≤ (T : ℝ)) :
    (law cfg T).expect (fun history =>
      if (current cfg (history (Fin.last T))).val ≠ {cfg.source} then 1 else 0) ≤
        (Fintype.card Vertex : ℝ) ^ (-(α + 1)) := by
  rw [final_marginal cfg T (fun W => if W.val ≠ {cfg.source} then (1 : ℝ) else 0)]
  exact cfg.failure_probability hpacking α T hsteps

theorem positive_initial (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) : history 0 = none := by
  have h := (Distribution.pure none).positive_trajectory_state (step cfg) T history
    hpositive (0 : Fin (T + 1))
  by_contra hne
  simpa [Distribution.evolve, Distribution.pure_weight, hne] using h

theorem positive_step (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) (t : Fin T) :
    ∃ outcome : cfg.Outcome (current cfg (history t.castSucc)),
      0 < ((cfg.phaseConfig (current cfg (history t.castSucc))).law).weight outcome ∧
      history t.succ = some ⟨current cfg (history t.castSucc), outcome⟩ := by
  have h := (Distribution.pure none).positive_trajectory_transition (step cfg) T history
    hpositive t
  obtain ⟨outcome, hp, heq⟩ := positive_map
    (cfg.phaseConfig (current cfg (history t.castSucc))).law
    (fun outcome => (some ⟨current cfg (history t.castSucc), outcome⟩ : Memory cfg))
    (history t.succ) h
  exact ⟨outcome, hp, heq.symm⟩

/-- The actual phase outcome stored at time `t+1`, with its dependent input
type transported to the remaining set at time `t`. -/
def outcomeAt (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) (t : Fin T) :
    cfg.Outcome (current cfg (history t.castSucc)) :=
  Classical.choose (positive_step cfg T history hpositive t)

theorem outcomeAt_positive (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) (t : Fin T) :
    0 < ((cfg.phaseConfig (current cfg (history t.castSucc))).law).weight
      (outcomeAt cfg T history hpositive t) :=
  (Classical.choose_spec (positive_step cfg T history hpositive t)).1

theorem next_at (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) (t : Fin T) :
    current cfg (history t.succ) = cfg.next (current cfg (history t.castSucc))
      (outcomeAt cfg T history hpositive t) := by
  rw [(Classical.choose_spec (positive_step cfg T history hpositive t)).2]
  rfl

theorem current_initial (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) :
    current cfg (history 0) = cfg.initial := by
  rw [positive_initial cfg T history hpositive]
  rfl

theorem remaining_decreases (T : ℕ) (history : History cfg T)
    (hpositive : 0 < (law cfg T).weight history) (t : Fin T) :
    (current cfg (history t.succ)).val ⊆ (current cfg (history t.castSucc)).val := by
  rw [next_at cfg T history hpositive t]
  exact cfg.next_subset _ _

end
end Congest.RecordedHierarchy
