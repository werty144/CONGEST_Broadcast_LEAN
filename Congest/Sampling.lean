import Mathlib

/-!
# Finite pseudoflow walks and hierarchy progress

This file proves the finite-dimensional arithmetic underlying Appendix A.3--A.5
of `Optimal Congest Broadcast`.  It contains no paper-specific axioms.

`Flow` describes the nonblue vertices.  The flow into blue vertices is aggregated
in `sink`; blue vertices are absorbing.  `mass` is the explicitly defined linear
evolution of expected active token counts.  Identifying this evolution with a
particular distributed randomized program is a separate semantic obligation.
-/

open scoped BigOperators

namespace Congest.Sampling

noncomputable section

/-- Dividing by a zero capacity uses Lean's total division, with `0 / 0 = 0`. -/
theorem scaled_le {a cap f : ℝ} (ha : a ≤ cap) (hcap : 0 ≤ cap)
    (hf : 0 ≤ f) : a * (f / cap) ≤ f := by
  rcases eq_or_lt_of_le hcap with hzero | hpos
  · simp [← hzero, hf]
  · calc
      a * (f / cap) ≤ cap * (f / cap) :=
        mul_le_mul_of_nonneg_right ha (div_nonneg hf hcap)
      _ = f := mul_div_cancel₀ f hpos.ne'

variable (V : Type*) [Fintype V]

/-- A pseudoflow restricted to its active (nonblue) vertices. -/
structure Flow where
  injection : V → ℝ
  arc : V → V → ℝ
  sink : V → ℝ
  injection_nonneg : ∀ v, 0 ≤ injection v
  arc_nonneg : ∀ u v, 0 ≤ arc u v
  sink_nonneg : ∀ v, 0 ≤ sink v

namespace Flow

variable {V} (F : Flow V)

def inflow (v : V) : ℝ := ∑ u, F.arc u v
def outflow (v : V) : ℝ := (∑ u, F.arc v u) + F.sink v
def capacity (v : V) : ℝ := max (F.outflow v) (F.injection v + F.inflow v)
def transition (u v : V) : ℝ := F.arc u v / F.capacity u
def absorb (u : V) : ℝ := F.sink u / F.capacity u
def kill (u : V) : ℝ := 1 - F.outflow u / F.capacity u

def mass : ℕ → V → ℝ
  | 0, v => F.injection v
  | t + 1, v => ∑ u, mass t u * F.transition u v

@[simp] theorem mass_zero (v : V) : F.mass 0 v = F.injection v := rfl
@[simp] theorem mass_succ (t : ℕ) (v : V) :
    F.mass (t + 1) v = ∑ u, F.mass t u * F.transition u v := rfl

/-- Visits before the first `T` transitions, including time zero. -/
def visits (T : ℕ) (v : V) : ℝ := ∑ t ∈ Finset.range T, F.mass t v
def live (T : ℕ) : ℝ := ∑ v, F.mass T v
def successes (T : ℕ) : ℝ := ∑ v, F.visits T v * F.absorb v
def deaths (T : ℕ) : ℝ := ∑ v, F.visits T v * F.kill v
def moves (T : ℕ) : ℝ := ∑ v, F.visits T v * (F.outflow v / F.capacity v)
def injectionTotal : ℝ := ∑ v, F.injection v
def volume : ℝ := ∑ v, F.outflow v
def defect : ℝ := ∑ v, |F.outflow v - F.inflow v - F.injection v|
def objective (H : ℕ) : ℝ := F.defect + F.volume / (8 * (H : ℝ)) - F.injectionTotal / 2

theorem inflow_nonneg (v : V) : 0 ≤ F.inflow v :=
  Finset.sum_nonneg fun _ _ => F.arc_nonneg _ _

theorem outflow_nonneg (v : V) : 0 ≤ F.outflow v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => F.arc_nonneg _ _) (F.sink_nonneg v)

theorem capacity_nonneg (v : V) : 0 ≤ F.capacity v :=
  (F.outflow_nonneg v).trans (le_max_left _ _)

theorem outflow_le_capacity (v : V) : F.outflow v ≤ F.capacity v := le_max_left _ _

theorem injection_inflow_le_capacity (v : V) :
    F.injection v + F.inflow v ≤ F.capacity v := le_max_right _ _

theorem transition_nonneg (u v : V) : 0 ≤ F.transition u v :=
  div_nonneg (F.arc_nonneg u v) (F.capacity_nonneg u)

theorem absorb_nonneg (v : V) : 0 ≤ F.absorb v :=
  div_nonneg (F.sink_nonneg v) (F.capacity_nonneg v)

theorem kill_nonneg (v : V) : 0 ≤ F.kill v := by
  unfold kill
  rcases eq_or_lt_of_le (F.capacity_nonneg v) with hz | hp
  · simp [← hz]
  · exact sub_nonneg.mpr ((div_le_one hp).mpr (F.outflow_le_capacity v))

theorem mass_nonneg (t : ℕ) (v : V) : 0 ≤ F.mass t v := by
  induction t generalizing v with
  | zero => exact F.injection_nonneg v
  | succ t ih =>
      exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (ih u) (F.transition_nonneg u v)

theorem visits_nonneg (t : ℕ) (v : V) : 0 ≤ F.visits t v :=
  Finset.sum_nonneg fun _ _ => F.mass_nonneg _ _

theorem visits_recurrence (T : ℕ) (v : V) :
    F.visits (T + 1) v = F.injection v + ∑ u, F.visits T u * F.transition u v := by
  unfold visits
  rw [Finset.sum_range_succ']
  simp only [mass_succ, mass_zero, Finset.sum_mul]
  rw [Finset.sum_comm, add_comm]

/-- The cumulative-visit invariant from Appendix A.3. -/
theorem visits_le_capacity (T : ℕ) (v : V) : F.visits T v ≤ F.capacity v := by
  induction T generalizing v with
  | zero => simpa [visits] using F.capacity_nonneg v
  | succ T ih =>
      rw [F.visits_recurrence]
      calc
        F.injection v + ∑ u, F.visits T u * F.transition u v
            ≤ F.injection v + ∑ u, F.arc u v := by
              apply add_le_add_left
              exact Finset.sum_le_sum fun u _ =>
                scaled_le (ih u) (F.capacity_nonneg u) (F.arc_nonneg u v)
        _ ≤ F.capacity v := F.injection_inflow_le_capacity v

/-- Expected traversals of a directed arc never exceed its pseudoflow value. -/
theorem crossings_le (T : ℕ) (u v : V) :
    F.visits T u * F.transition u v ≤ F.arc u v :=
  scaled_le (F.visits_le_capacity T u) (F.capacity_nonneg u) (F.arc_nonneg u v)

theorem undirected_crossings_le_eight (T : ℕ) (u v : V)
    (huv : F.arc u v ≤ 4) (hvu : F.arc v u ≤ 4) :
    F.visits T u * F.transition u v + F.visits T v * F.transition v u ≤ 8 := by
  have h₁ := F.crossings_le T u v
  have h₂ := F.crossings_le T v u
  linarith

theorem moves_le_volume (T : ℕ) : F.moves T ≤ F.volume := by
  exact Finset.sum_le_sum fun v _ =>
    scaled_le (F.visits_le_capacity T v) (F.capacity_nonneg v) (F.outflow_nonneg v)

theorem capacity_mul_kill (v : V) :
    F.capacity v * F.kill v = F.capacity v - F.outflow v := by
  rcases eq_or_lt_of_le (F.capacity_nonneg v) with hz | hp
  · have ho : F.outflow v = 0 := le_antisymm (by simpa [← hz] using F.outflow_le_capacity v)
        (F.outflow_nonneg v)
    simp [kill, ← hz, ho]
  · rw [kill, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']

theorem deaths_at_vertex_le (T : ℕ) (v : V) :
    F.visits T v * F.kill v ≤ |F.outflow v - F.inflow v - F.injection v| := by
  calc
    F.visits T v * F.kill v ≤ F.capacity v * F.kill v :=
      mul_le_mul_of_nonneg_right (F.visits_le_capacity T v) (F.kill_nonneg v)
    _ = F.capacity v - F.outflow v := F.capacity_mul_kill v
    _ ≤ |F.outflow v - F.inflow v - F.injection v| := by
      unfold capacity
      by_cases h : F.outflow v ≤ F.injection v + F.inflow v
      · rw [max_eq_right h]
        have hh := neg_le_abs (F.outflow v - F.inflow v - F.injection v)
        linarith
      · rw [max_eq_left (le_of_not_ge h), sub_self]
        exact abs_nonneg _

theorem deaths_le_defect (T : ℕ) : F.deaths T ≤ F.defect :=
  Finset.sum_le_sum fun v _ => F.deaths_at_vertex_le T v

def stepSuccesses (t : ℕ) : ℝ := ∑ v, F.mass t v * F.absorb v
def stepDeaths (t : ℕ) : ℝ := ∑ v, F.mass t v * F.kill v
def stepMoves (t : ℕ) : ℝ := ∑ v, F.mass t v * (F.outflow v / F.capacity v)

theorem live_succ (t : ℕ) :
    F.live (t + 1) = ∑ u, F.mass t u * ((∑ v, F.arc u v) / F.capacity u) := by
  unfold live
  simp only [mass_succ, transition]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div, Finset.mul_sum]

theorem step_balance (t : ℕ) :
    F.live (t + 1) + F.stepSuccesses t + F.stepDeaths t = F.live t := by
  rw [F.live_succ]
  unfold stepSuccesses stepDeaths live
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [absorb, kill, outflow, add_div]
  ring

theorem live_antitone : Antitone F.live := by
  apply antitone_nat_of_succ_le
  intro t
  have hs : 0 ≤ F.stepSuccesses t := Finset.sum_nonneg fun v _ =>
    mul_nonneg (F.mass_nonneg t v) (F.absorb_nonneg v)
  have hd : 0 ≤ F.stepDeaths t := Finset.sum_nonneg fun v _ =>
    mul_nonneg (F.mass_nonneg t v) (F.kill_nonneg v)
  have hb := F.step_balance t
  linarith

theorem step_moves_eq (t : ℕ) :
    F.stepMoves t = F.live (t + 1) + F.stepSuccesses t := by
  rw [F.live_succ]
  unfold stepMoves stepSuccesses
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  simp only [outflow, absorb, add_div, mul_add]

theorem live_succ_le_stepMoves (t : ℕ) : F.live (t + 1) ≤ F.stepMoves t := by
  rw [F.step_moves_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ =>
    mul_nonneg (F.mass_nonneg t v) (F.absorb_nonneg v))

theorem successes_succ (t : ℕ) :
    F.successes (t + 1) = F.successes t + F.stepSuccesses t := by
  unfold successes visits stepSuccesses
  simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]

theorem deaths_succ (t : ℕ) :
    F.deaths (t + 1) = F.deaths t + F.stepDeaths t := by
  unfold deaths visits stepDeaths
  simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]

theorem moves_eq_sum (T : ℕ) :
    F.moves T = ∑ t ∈ Finset.range T, F.stepMoves t := by
  unfold moves visits stepMoves
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Exact conservation of initial mass into live, successful, and dead mass. -/
theorem conservation (T : ℕ) :
    F.live T + F.successes T + F.deaths T = F.injectionTotal := by
  induction T with
  | zero => simp [live, mass, successes, deaths, visits, injectionTotal]
  | succ T ih =>
      rw [F.successes_succ, F.deaths_succ]
      have hb := F.step_balance T
      linarith

/-- Every unit of mass surviving `T` steps accounts for `T` moves. -/
theorem live_mul_time_le_moves (T : ℕ) : (T : ℝ) * F.live T ≤ F.moves T := by
  calc
    (T : ℝ) * F.live T = ∑ t ∈ Finset.range T, F.live T := by simp
    _ ≤ ∑ t ∈ Finset.range T, F.stepMoves t := by
      apply Finset.sum_le_sum
      intro t ht
      exact (F.live_antitone (Nat.succ_le_of_lt (Finset.mem_range.mp ht))).trans
        (F.live_succ_le_stepMoves t)
    _ = F.moves T := (F.moves_eq_sum T).symm

theorem live_le_volume_div (T : ℕ) (hT : 0 < T) : F.live T ≤ F.volume / T := by
  apply (le_div_iff₀ (by exact_mod_cast hT : (0 : ℝ) < T)).mpr
  have h := (F.live_mul_time_le_moves T).trans (F.moves_le_volume T)
  simpa [mul_comm] using h

/-- The expected-success lower bound before using the optimizer guarantee. -/
theorem success_lower_bound (T : ℕ) (hT : 0 < T) :
    F.injectionTotal - F.defect - F.volume / T ≤ F.successes T := by
  have hc := F.conservation T
  have hd := F.deaths_le_defect T
  have hl := F.live_le_volume_div T hT
  linarith

/-- A negative objective of the paper's required size gives at least `X / 2`
successful mass after `8 H` transitions. -/
theorem success_ge_half_comparator (H : ℕ) (hH : 0 < H) (X : ℝ)
    (hopt : F.objective H ≤ -X / 4) : X / 2 ≤ F.successes (8 * H) := by
  have hs := F.success_lower_bound (8 * H) (Nat.mul_pos (by decide) hH)
  have hd : 0 ≤ F.defect := Finset.sum_nonneg fun v _ => abs_nonneg _
  have hv : 0 ≤ F.volume := Finset.sum_nonneg fun v _ => F.outflow_nonneg v
  have hh : 0 ≤ F.volume / (8 * (H : ℝ)) := div_nonneg hv (by positivity)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hs
  unfold objective at hopt
  linarith

end Flow

section FiniteProbability

variable {Ω : Type*} [Fintype Ω]

/-- An explicit finite probability space; no measure-theoretic axioms are needed. -/
structure Distribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

namespace Distribution

def expect (μ : Distribution Ω) (f : Ω → ℝ) : ℝ := ∑ ω, μ.weight ω * f ω

def pure (ω : Ω) : Distribution Ω := by
  classical
  exact {
    weight := fun w => if w = ω then 1 else 0
    nonneg := fun w => by split_ifs <;> norm_num
    total := by simp
  }

@[simp] theorem pure_weight [DecidableEq Ω] (ω w : Ω) :
    (pure ω).weight w = if w = ω then 1 else 0 := by
  classical
  by_cases h : w = ω <;> simp [pure, h]

theorem expect_mono (μ : Distribution Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

theorem expect_nonneg (μ : Distribution Ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ μ.expect f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)

theorem expect_indicator_eq_weight [DecidableEq Ω] (μ : Distribution Ω) (a : Ω) :
    μ.expect (fun ω => if ω = a then 1 else 0) = μ.weight a := by
  simp [expect]

theorem expect_add (μ : Distribution Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_const (μ : Distribution Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, μ.total, one_mul]

theorem expect_mul (μ : Distribution Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expect_sum {I : Type*} [Fintype I] (μ : Distribution Ω) (f : I → Ω → ℝ) :
    μ.expect (fun ω => ∑ i, f i ω) = ∑ i, μ.expect (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Independent sampling on a finite family of finite probability spaces. -/
def independent {I : Type*} [Fintype I] [DecidableEq I] (μ : I → Distribution Ω) :
    Distribution (I → Ω) where
  weight ω := ∏ i, (μ i).weight (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (μ i).nonneg (ω i)
  total := by
    rw [← Fintype.prod_sum]
    simp only [fun i => (μ i).total, Finset.prod_const_one]

theorem expect_independent_product {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution Ω) (f : I → Ω → ℝ) :
    (independent μ).expect (fun ω => ∏ i, f i (ω i)) = ∏ i, (μ i).expect (f i) := by
  simp only [expect, independent, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm

theorem expect_independent_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution Ω) (i : I) (f : Ω → ℝ) :
    (independent μ).expect (fun ω => f (ω i)) = (μ i).expect f := by
  classical
  have h := expect_independent_product μ (fun j x => if j = i then f x else 1)
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, if_true,
    expect, mul_ite, mul_one, Finset.sum_ite_irrel, fun j => (μ j).total] using h

theorem expect_independent_sum {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution Ω) (f : I → Ω → ℝ) :
    (independent μ).expect (fun ω => ∑ i, f i (ω i)) = ∑ i, (μ i).expect (f i) := by
  rw [(independent μ).expect_sum]
  exact Finset.sum_congr rfl fun i _ => expect_independent_coordinate μ i (f i)

theorem expect_independent_pair {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution Ω) (i j : I) (hij : i ≠ j) (f g : Ω → ℝ) :
    (independent μ).expect (fun ω => f (ω i) * g (ω j)) =
      (μ i).expect f * (μ j).expect g := by
  classical
  have h := expect_independent_product μ
    (fun k x => (if k = i then f x else 1) * (if k = j then g x else 1))
  have hfactor (k : I) :
      (μ k).expect (fun x => (if k = i then f x else 1) * (if k = j then g x else 1)) =
        (if k = i then (μ i).expect f else 1) * (if k = j then (μ j).expect g else 1) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [hi]
      · simp only [hi, hj, if_false, one_mul]
        exact (μ k).expect_const 1
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true] at h
  calc
    (independent μ).expect (fun ω => f (ω i) * g (ω j)) = _ := h
    _ = ∏ k, (if k = i then (μ i).expect f else 1) *
        (if k = j then (μ j).expect g else 1) := Finset.prod_congr rfl fun k _ => hfactor k
    _ = (μ i).expect f * (μ j).expect g := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]

def bernoulli (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Distribution Bool where
  weight b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp, sub_nonneg.mpr hp']
  total := by simp

@[simp] theorem bernoulli_true (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulli p hp hp').expect (fun b => if b then 1 else 0) = p := by
  simp [expect, bernoulli]

@[simp] theorem bernoulli_false (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulli p hp hp').expect (fun b => if b then 0 else 1) = 1 - p := by
  simp [expect, bernoulli]

/-- Finite Markov inequality for a natural-valued random variable. -/
theorem probability_positive_le_expect (μ : Distribution Ω) (N : Ω → ℕ) :
    μ.expect (fun ω => if 0 < N ω then 1 else 0) ≤ μ.expect (fun ω => (N ω : ℝ)) := by
  apply μ.expect_mono
  intro ω
  split_ifs with h
  · exact_mod_cast h
  · positivity

/-- The algebra of capped hierarchy progress, with rejection represented by an
explicit event on a finite probability space.  The lower bound on ideal
successes is an input; this theorem does not assume the progress conclusion. -/
theorem capped_progress (μ : Distribution Ω) (accepted : Ω → Prop)
    [DecidablePred accepted] (S D : Ω → ℝ) (r n : ℝ)
    (hr : 0 < r) (hn : 0 ≤ n) (hD : ∀ ω, 0 ≤ D ω)
    (hgood : ∀ ω, accepted ω → S ω ≤ r * D ω + r * n / 16)
    (hbad : ∀ ω, ¬ accepted ω → S ω ≤ r * n)
    (hlower : r * n / 8 ≤ μ.expect S)
    (hfailure : μ.expect (fun ω => if accepted ω then 0 else 1) ≤ 1 / 32) :
    n / 32 ≤ μ.expect D := by
  have pointwise (ω : Ω) :
      S ω ≤ r * D ω + r * n / 16 + r * n * (if accepted ω then 0 else 1) := by
    by_cases h : accepted ω
    · simpa [h] using hgood ω h
    · have h₁ := hbad ω h
      have h₂ := mul_nonneg hr.le (hD ω)
      have h₃ := mul_nonneg hr.le hn
      simp only [h, if_false, mul_one]
      linarith
  have hu := μ.expect_mono pointwise
  rw [μ.expect_add, μ.expect_add, μ.expect_mul, μ.expect_const, μ.expect_mul] at hu
  have hf := mul_le_mul_of_nonneg_left hfailure (mul_nonneg hr.le hn)
  have hineq : r * (n / 32) ≤ r * μ.expect D := by nlinarith
  exact (mul_le_mul_iff_right₀ hr).mp hineq

/-- The algorithm removes exactly the origins whose successful-token count
reaches `r / 16`, provided the congestion check accepts. -/
def removedCount {V : Type*} [Fintype V] (accepted : Ω → Prop) [DecidablePred accepted]
    (S : Ω → V → ℝ) (r : ℝ) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun v => accepted ω ∧ r / 16 ≤ S ω v).card

def remainingCount {V : Type*} [Fintype V] (accepted : Ω → Prop) [DecidablePred accepted]
    (S : Ω → V → ℝ) (r : ℝ) (ω : Ω) : ℕ :=
  Fintype.card V - removedCount accepted S r ω

omit [Fintype Ω] in
theorem successful_count_le {V : Type*} [Fintype V]
    (accepted : Ω → Prop) [DecidablePred accepted] (S : Ω → V → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hbound : ∀ ω v, S ω v ≤ r) (ω : Ω) (haccept : accepted ω) :
    (∑ v, S ω v) ≤ r * removedCount accepted S r ω + r * Fintype.card V / 16 := by
  have hp (v : V) : S ω v ≤
      r * (if accepted ω ∧ r / 16 ≤ S ω v then 1 else 0) + r / 16 := by
    by_cases h : r / 16 ≤ S ω v
    · simp only [haccept, h, and_self, if_true, mul_one]
      have hb := hbound ω v
      linarith
    · simp only [haccept, h, and_false, if_false, mul_zero, zero_add]
      exact le_of_not_ge h
  calc
    (∑ v, S ω v) ≤ ∑ v, (r * (if accepted ω ∧ r / 16 ≤ S ω v then 1 else 0) + r / 16) :=
      Finset.sum_le_sum fun v _ => hp v
    _ = r * removedCount accepted S r ω + r * Fintype.card V / 16 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp only [removedCount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem threshold_progress {V : Type*} [Fintype V]
    (μ : Distribution Ω) (accepted : Ω → Prop) [DecidablePred accepted]
    (S : Ω → V → ℝ) (r : ℝ) (hr : 0 < r) (hbound : ∀ ω v, S ω v ≤ r)
    (hlower : r * Fintype.card V / 8 ≤ μ.expect (fun ω => ∑ v, S ω v))
    (hfailure : μ.expect (fun ω => if accepted ω then 0 else 1) ≤ 1 / 32) :
    (Fintype.card V : ℝ) / 32 ≤ μ.expect (fun ω => (removedCount accepted S r ω : ℝ)) := by
  apply μ.capped_progress accepted (fun ω => ∑ v, S ω v)
    (fun ω => (removedCount accepted S r ω : ℝ)) r (Fintype.card V)
    hr (by positivity) (fun _ => by positivity)
  · exact fun ω h => successful_count_le accepted S r hr.le hbound ω h
  · intro ω _
    calc
      (∑ v, S ω v) ≤ ∑ _v : V, r := Finset.sum_le_sum fun v _ => hbound ω v
      _ = r * Fintype.card V := by simp [mul_comm]
  · exact hlower
  · exact hfailure

omit [Fintype Ω] in
theorem remaining_add_removed {V : Type*} [Fintype V]
    (accepted : Ω → Prop) [DecidablePred accepted] (S : Ω → V → ℝ) (r : ℝ) (ω : Ω) :
    (remainingCount accepted S r ω : ℝ) + removedCount accepted S r ω = Fintype.card V := by
  have hle : removedCount accepted S r ω ≤ Fintype.card V :=
    Finset.card_filter_le _ _
  unfold remainingCount
  rw [Nat.cast_sub hle]
  ring

/-- The one-phase `31/32` contraction with the threshold rule and rejection
semantics fully defined. -/
theorem threshold_contraction {V : Type*} [Fintype V]
    (μ : Distribution Ω) (accepted : Ω → Prop) [DecidablePred accepted]
    (S : Ω → V → ℝ) (r : ℝ) (hr : 0 < r) (hbound : ∀ ω v, S ω v ≤ r)
    (hlower : r * Fintype.card V / 8 ≤ μ.expect (fun ω => ∑ v, S ω v))
    (hfailure : μ.expect (fun ω => if accepted ω then 0 else 1) ≤ 1 / 32) :
    μ.expect (fun ω => (remainingCount accepted S r ω : ℝ)) ≤
      (31 / 32) * Fintype.card V := by
  have hd := μ.threshold_progress accepted S r hr hbound hlower hfailure
  have heq : μ.expect (fun ω => (remainingCount accepted S r ω : ℝ) +
      removedCount accepted S r ω) = Fintype.card V := by
    have hp := funext (remaining_add_removed accepted S r)
    rw [hp, μ.expect_const]
  rw [μ.expect_add] at heq
  linarith

/-- Sampling from a finite distribution and then from its state-dependent kernel. -/
def bind {Β : Type*} [Fintype Β] (μ : Distribution Ω)
    (K : Ω → Distribution Β) : Distribution Β where
  weight b := ∑ ω, μ.weight ω * (K ω).weight b
  nonneg b := Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) ((K ω).nonneg b)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun ω => (K ω).total, mul_one]
    exact μ.total

theorem expect_bind {Β : Type*} [Fintype Β] (μ : Distribution Ω)
    (K : Ω → Distribution Β) (f : Β → ℝ) :
    (μ.bind K).expect f = μ.expect (fun ω => (K ω).expect f) := by
  simp only [expect, bind, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem expect_pure (ω : Ω) (f : Ω → ℝ) : (pure ω).expect f = f ω := by
  classical
  simp [expect, pure]

def map {Β : Type*} [Fintype Β] (μ : Distribution Ω) (f : Ω → Β) : Distribution Β :=
  μ.bind (fun ω => pure (f ω))

theorem expect_map {Β : Type*} [Fintype Β] (μ : Distribution Ω) (f : Ω → Β) (g : Β → ℝ) :
    (μ.map f).expect g = μ.expect (fun ω => g (f ω)) := by
  rw [map, expect_bind]
  simp only [expect_pure]

/-- Averaging over the coloring and then over the token randomness. -/
theorem averaged_successes {C : Type*} [Fintype C] (colors : Distribution C)
    (K : C → Distribution Ω) (S : Ω → ℝ) (X : C → ℝ) (r n : ℝ)
    (hcolor : r * n / 4 ≤ colors.expect X)
    (htoken : ∀ c, X c / 2 ≤ (K c).expect S) :
    r * n / 8 ≤ (colors.bind K).expect S := by
  rw [colors.expect_bind]
  have h := colors.expect_mono htoken
  have heq : colors.expect (fun c => X c / 2) = colors.expect X / 2 := by
    simp only [div_eq_mul_inv, expect, Finset.sum_mul, mul_assoc]
  rw [heq] at h
  linarith

/-- A possibly time-dependent finite Markov process. -/
def evolve (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω) : ℕ → Distribution Ω
  | 0 => μ
  | t + 1 => (evolve μ K t).bind (K t)

/-- The complete finite trajectory, including time zero, generated by fresh
kernel sampling at every transition. -/
def trajectories (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω) :
    (T : ℕ) → Distribution (Fin (T + 1) → Ω)
  | 0 => μ.map (fun x _ => x)
  | T + 1 => (trajectories μ K T).bind (fun trace =>
      (K T (trace (Fin.last T))).map (fun x => Fin.snoc trace x))

theorem trajectory_last (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω)
    (T : ℕ) (f : Ω → ℝ) :
    (μ.trajectories K T).expect (fun trace => f (trace (Fin.last T))) =
      (μ.evolve K T).expect f := by
  induction T generalizing f with
  | zero => simp [trajectories, expect_map, evolve]
  | succ T ih =>
      simp only [trajectories, expect_bind, expect_map, Fin.snoc_last, evolve]
      exact ih (fun x => (K T x).expect f)

theorem trajectory_transition (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω)
    (T : ℕ) (t : Fin T) (g : Ω → Ω → ℝ) :
    (μ.trajectories K T).expect (fun trace => g (trace t.castSucc) (trace t.succ)) =
      (μ.evolve K t.val).expect (fun x => (K t.val x).expect (g x)) := by
  induction T with
  | zero => exact Fin.elim0 t
  | succ T ih =>
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simp only [trajectories, expect_bind, expect_map, Fin.succ_last,
          Fin.snoc_castSucc, Fin.snoc_last]
        exact μ.trajectory_last K T (fun x => (K T x).expect (g x))
      · simp only [trajectories, expect_bind, expect_map, Fin.succ_castSucc,
          Fin.snoc_castSucc, expect_const]
        exact ih i

theorem trajectory_transition_probability [DecidableEq Ω]
    (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω) (T : ℕ) (t : Fin T) (a b : Ω) :
    (μ.trajectories K T).expect
      (fun trace => if trace t.castSucc = a ∧ trace t.succ = b then 1 else 0) =
      (μ.evolve K t.val).weight a * (K t.val a).weight b := by
  have hp (x y : Ω) : (if x = a ∧ y = b then (1 : ℝ) else 0) =
      (if x = a then 1 else 0) * (if y = b then 1 else 0) := by
    by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]
  simp_rw [hp]
  rw [μ.trajectory_transition K T t
    (fun x y => (if x = a then (1 : ℝ) else 0) * (if y = b then 1 else 0))]
  simp only [expect_mul, expect_indicator_eq_weight]
  simp [expect]

theorem trajectory_marginal (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω)
    (T : ℕ) (t : Fin (T + 1)) (f : Ω → ℝ) :
    (μ.trajectories K T).expect (fun trace => f (trace t)) = (μ.evolve K t.val).expect f := by
  induction T with
  | zero =>
      have ht : t = 0 := Fin.eq_zero t
      subst t
      simp [trajectories, expect_map, evolve]
  | succ T ih =>
      refine Fin.lastCases ?_ (fun i => ?_) t
      · exact μ.trajectory_last K (T + 1) f
      · simp only [trajectories, expect_bind, expect_map, Fin.snoc_castSucc, expect_const]
        exact ih i

theorem weight_le_event_probability (μ : Distribution Ω) (event : Ω → Prop)
    [DecidablePred event] (ω : Ω) (hω : event ω) :
    μ.weight ω ≤ μ.expect (fun w => if event w then 1 else 0) := by
  have hs := Finset.single_le_sum
    (f := fun w => μ.weight w * (if event w then (1 : ℝ) else 0))
    (fun w _ => mul_nonneg (μ.nonneg w) (by split_ifs <;> norm_num)) (Finset.mem_univ ω)
  simpa only [hω, if_true, mul_one] using hs

/-- Every transition of a positive-probability trajectory has positive kernel
probability. This supplies a deterministic support fact for path extraction. -/
theorem positive_trajectory_transition [DecidableEq Ω]
    (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω) (T : ℕ)
    (trace : Fin (T + 1) → Ω) (htrace : 0 < (μ.trajectories K T).weight trace) (t : Fin T) :
    0 < (K t.val (trace t.castSucc)).weight (trace t.succ) := by
  have hw := (μ.trajectories K T).weight_le_event_probability
    (fun w => w t.castSucc = trace t.castSucc ∧ w t.succ = trace t.succ) trace ⟨rfl, rfl⟩
  rw [μ.trajectory_transition_probability] at hw
  have hp := htrace.trans_le hw
  rcases mul_pos_iff.mp hp with h | h
  · exact h.2
  · have hn := (μ.evolve K t.val).nonneg (trace t.castSucc)
    linarith

theorem positive_trajectory_state [DecidableEq Ω]
    (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω) (T : ℕ)
    (trace : Fin (T + 1) → Ω) (htrace : 0 < (μ.trajectories K T).weight trace)
    (t : Fin (T + 1)) : 0 < (μ.evolve K t.val).weight (trace t) := by
  have hw := (μ.trajectories K T).weight_le_event_probability
    (fun w => w t = trace t) trace rfl
  rw [μ.trajectory_marginal K T t (fun w => if w = trace t then (1 : ℝ) else 0),
    expect_indicator_eq_weight] at hw
  exact htrace.trans_le hw

/-- Pointwise expected contraction of each transition implies contraction after
an arbitrary number of transitions.  The kernels can depend on the entire
finite state, so the state can include the algorithm's history. -/
theorem expectation_evolve_le (μ : Distribution Ω) (K : ℕ → Ω → Distribution Ω)
    (N : Ω → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstep : ∀ t ω, (K t ω).expect N ≤ ρ * N ω) (T : ℕ) :
    (μ.evolve K T).expect N ≤ ρ ^ T * μ.expect N := by
  induction T with
  | zero => simp [evolve]
  | succ T ih =>
      calc
        (μ.evolve K (T + 1)).expect N
            = (μ.evolve K T).expect (fun ω => (K T ω).expect N) :=
              (μ.evolve K T).expect_bind (K T) N
        _ ≤ (μ.evolve K T).expect (fun ω => ρ * N ω) :=
          (μ.evolve K T).expect_mono (hstep T)
        _ = ρ * (μ.evolve K T).expect N := (μ.evolve K T).expect_mul ρ N
        _ ≤ ρ * (ρ ^ T * μ.expect N) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (T + 1) * μ.expect N := by ring

theorem probability_evolve_positive_le (μ : Distribution Ω)
    (K : ℕ → Ω → Distribution Ω) (N : Ω → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstep : ∀ t ω, (K t ω).expect (fun w => (N w : ℝ)) ≤ ρ * (N ω : ℝ))
    (T : ℕ) :
    (μ.evolve K T).expect (fun ω => if 0 < N ω then 1 else 0)
      ≤ ρ ^ T * μ.expect (fun ω => (N ω : ℝ)) :=
  ((μ.evolve K T).probability_positive_le_expect N).trans
    (μ.expectation_evolve_le K (fun ω => (N ω : ℝ)) ρ hρ hstep T)

theorem contraction_power_le_exp (T : ℕ) :
    (31 / 32 : ℝ) ^ T ≤ Real.exp (-(T : ℝ) / 32) := by
  have he := Real.add_one_le_exp (-(1 / 32 : ℝ))
  have hb : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32 : ℝ)) := by linarith
  calc
    (31 / 32 : ℝ) ^ T ≤ Real.exp (-(1 / 32 : ℝ)) ^ T :=
      pow_le_pow_left₀ (by norm_num) hb T
    _ = Real.exp (-(T : ℝ) / 32) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- The exact high-probability estimate used in Appendix A.4.  All probability
operations are concrete finite sums. -/
theorem hierarchy_failure_bound (μ : Distribution Ω)
    (K : ℕ → Ω → Distribution Ω) (N : Ω → ℕ) (n α : ℝ) (T : ℕ)
    (hn : 0 < n) (hinit : μ.expect (fun ω => (N ω : ℝ)) ≤ n)
    (hstep : ∀ t ω, (K t ω).expect (fun w => (N w : ℝ)) ≤ (31 / 32) * (N ω : ℝ))
    (hsteps : 32 * (α + 2) * Real.log n ≤ (T : ℝ)) :
    (μ.evolve K T).expect (fun ω => if 0 < N ω then 1 else 0)
      ≤ n ^ (-(α + 1)) := by
  calc
    (μ.evolve K T).expect (fun ω => if 0 < N ω then 1 else 0)
        ≤ (31 / 32 : ℝ) ^ T * μ.expect (fun ω => (N ω : ℝ)) :=
          μ.probability_evolve_positive_le K N (31 / 32) (by norm_num) hstep T
    _ ≤ (31 / 32 : ℝ) ^ T * n :=
      mul_le_mul_of_nonneg_left hinit (pow_nonneg (by norm_num) T)
    _ ≤ Real.exp (-(T : ℝ) / 32) * n :=
      mul_le_mul_of_nonneg_right (contraction_power_le_exp T) hn.le
    _ = Real.exp (Real.log n - (T : ℝ) / 32) := by
      nth_rw 1 [← Real.exp_log hn]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (Real.log n * (-(α + 1))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = n ^ (-(α + 1)) := (Real.rpow_def_of_pos hn _).symm

theorem indicator_exponential_moment (μ : Distribution Ω) (event : Ω → Bool) :
    μ.expect (fun ω => Real.exp (2 * (if event ω then 1 else 0))) =
      1 + (Real.exp 2 - 1) * μ.expect (fun ω => if event ω then 1 else 0) := by
  have hp (ω : Ω) : Real.exp (2 * (if event ω then 1 else 0)) =
      1 + (Real.exp 2 - 1) * (if event ω then 1 else 0) := by
    cases event ω <;> simp
  rw [funext hp, μ.expect_add, μ.expect_const, μ.expect_mul]

/-- A finite-product exponential-moment bound for independent indicators. -/
theorem independent_exponential_moment {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution Ω) (event : I → Ω → Bool) :
    (independent μ).expect (fun ω => Real.exp (2 * ∑ i, if event i (ω i) then 1 else 0)) ≤
      Real.exp ((Real.exp 2 - 1) * ∑ i, (μ i).expect (fun w => if event i w then 1 else 0)) := by
  have hp (ω : I → Ω) : Real.exp (2 * ∑ i, if event i (ω i) then 1 else 0) =
      ∏ i, Real.exp (2 * (if event i (ω i) then 1 else 0)) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [funext hp, expect_independent_product μ
    (fun i w => Real.exp (2 * (if event i w then (1 : ℝ) else 0)))]
  simp_rw [indicator_exponential_moment]
  calc
    (∏ i, (1 + (Real.exp 2 - 1) * (μ i).expect (fun w => if event i w then 1 else 0)))
        ≤ ∏ i, Real.exp ((Real.exp 2 - 1) * (μ i).expect (fun w => if event i w then 1 else 0)) := by
          apply Finset.prod_le_prod
          · intro i _
            have he := Real.add_one_le_exp (2 : ℝ)
            have hi := (μ i).expect_nonneg
              (f := fun w => if event i w then (1 : ℝ) else 0)
              (fun w => by dsimp only; split_ifs <;> norm_num)
            nlinarith
          · intro i _
            simpa [add_comm] using Real.add_one_le_exp
              ((Real.exp 2 - 1) * (μ i).expect (fun w => if event i w then 1 else 0))
    _ = Real.exp ((Real.exp 2 - 1) * ∑ i, (μ i).expect (fun w => if event i w then 1 else 0)) := by
      rw [← Real.exp_sum, Finset.mul_sum]

theorem exponential_markov (μ : Distribution Ω) (Z : Ω → ℝ) (B : ℝ) :
    μ.expect (fun ω => if B < Z ω then 1 else 0) ≤
      Real.exp (-2 * B) * μ.expect (fun ω => Real.exp (2 * Z ω)) := by
  have hp (ω : Ω) : (if B < Z ω then (1 : ℝ) else 0) ≤
      Real.exp (-2 * B) * Real.exp (2 * Z ω) := by
    by_cases h : B < Z ω
    · simp only [h, if_true]
      rw [← Real.exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith)
    · simp only [h, if_false]
      positivity
  have h := μ.expect_mono hp
  rwa [μ.expect_mul] at h

/-- A Chernoff bound sufficient for the paper's constants. It is proved here
from finite-product expectations, not postulated as an external result. -/
theorem independent_indicator_tail {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution Ω) (event : I → Ω → Bool) (B : ℝ)
    (hmean : (∑ i, (μ i).expect (fun w => if event i w then 1 else 0)) ≤ 8)
    (hB : 8 * (Real.exp 2 - 1) ≤ B) :
    (independent μ).expect (fun ω => if B < (∑ i, if event i (ω i) then 1 else 0) then 1 else 0)
      ≤ Real.exp (-B) := by
  have he : 0 ≤ Real.exp 2 - 1 := by have h := Real.add_one_le_exp (2 : ℝ); linarith
  calc
    (independent μ).expect (fun ω => if B < (∑ i, if event i (ω i) then 1 else 0) then 1 else 0)
        ≤ Real.exp (-2 * B) * (independent μ).expect
          (fun ω => Real.exp (2 * ∑ i, if event i (ω i) then 1 else 0)) :=
            (independent μ).exponential_markov _ B
    _ ≤ Real.exp (-2 * B) *
        Real.exp ((Real.exp 2 - 1) * ∑ i, (μ i).expect (fun w => if event i w then 1 else 0)) :=
          mul_le_mul_of_nonneg_left (independent_exponential_moment μ event) (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * B) * Real.exp ((Real.exp 2 - 1) * 8) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean he)
    _ = Real.exp (-2 * B + (Real.exp 2 - 1) * 8) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)

theorem union_bound {E : Type*} [Fintype E] (μ : Distribution Ω)
    (bad : E → Ω → Prop) [∀ e, DecidablePred (bad e)] :
    μ.expect (fun ω => if ∃ e, bad e ω then 1 else 0) ≤
      ∑ e, μ.expect (fun ω => if bad e ω then 1 else 0) := by
  classical
  rw [← μ.expect_sum]
  apply μ.expect_mono
  intro ω
  by_cases h : ∃ e, bad e ω
  · simp only [h, if_true]
    obtain ⟨e, he⟩ := h
    have hs := Finset.single_le_sum
      (f := fun e : E => if bad e ω then (1 : ℝ) else 0)
      (fun e _ => by dsimp only; split_ifs <;> norm_num) (Finset.mem_univ e)
    simpa [he] using hs
  · simp only [h, if_false]
    exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num

/-- Simultaneous congestion over any finite family of edges. Each token is one
coordinate of the product distribution, and each edge event can depend on the
token's entire trajectory. -/
theorem congestion_union_bound {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    (μ : I → Distribution Ω) (uses : E → I → Ω → Bool) (B : ℝ)
    (hmean : ∀ e, (∑ i, (μ i).expect (fun w => if uses e i w then 1 else 0)) ≤ 8)
    (hB : 8 * (Real.exp 2 - 1) ≤ B) :
    (independent μ).expect (fun ω => if ∃ e, B < (∑ i, if uses e i (ω i) then 1 else 0)
      then 1 else 0) ≤ Fintype.card E * Real.exp (-B) := by
  calc
    (independent μ).expect (fun ω => if ∃ e, B < (∑ i, if uses e i (ω i) then 1 else 0)
        then 1 else 0)
        ≤ ∑ e, (independent μ).expect
          (fun ω => if B < (∑ i, if uses e i (ω i) then 1 else 0) then 1 else 0) :=
            (independent μ).union_bound _
    _ ≤ ∑ _e : E, Real.exp (-B) :=
      Finset.sum_le_sum fun e _ => independent_indicator_tail μ (uses e) B (hmean e) hB
    _ = Fintype.card E * Real.exp (-B) := by simp

omit [Fintype Ω] in
theorem logarithmic_cap_suffices (n cap : ℝ) (hn : 2 ≤ n)
    (hcap : 64 * Real.log (2 * n) ≤ cap) : 8 * (Real.exp 2 - 1) ≤ cap := by
  have he : Real.exp 1 ≤ 3 := by have h := Real.exp_one_lt_d9; linarith
  have he' : Real.exp 2 ≤ 9 := by
    have hp := Real.exp_pos (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hl : 1 ≤ Real.log (2 * n) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  linarith

omit [Fintype Ω] in
theorem exponential_cap_le_inverse_power (n cap : ℝ) (hn : 0 < n)
    (hcap : 64 * Real.log (2 * n) ≤ cap) :
    Real.exp (-cap) ≤ 1 / (2 * n) ^ 64 := by
  have heq : Real.exp ((64 : ℝ) * Real.log (2 * n)) = (2 * n) ^ 64 := by
    simpa only [Real.exp_log (by positivity : 0 < 2 * n)] using
      Real.exp_nat_mul (Real.log (2 * n)) 64
  calc
    Real.exp (-cap) ≤ Real.exp (-(64 * Real.log (2 * n))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (2 * n) ^ 64 := by rw [Real.exp_neg, heq, one_div]

omit [Fintype Ω] in
theorem congestion_error_le_one_div_64 (n : ℝ) (hn : 1 ≤ n) :
    n ^ 2 / (2 * n) ^ 64 ≤ 1 / 64 := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hp : n ^ 2 ≤ n ^ 6 := pow_le_pow_right₀ hn (by decide)
  have hq : (2 * n) ^ 6 ≤ (2 * n) ^ 64 := pow_le_pow_right₀ (by linarith) (by decide)
  have hden : 64 * n ^ 2 ≤ (2 * n) ^ 64 := by
    calc
      64 * n ^ 2 ≤ 64 * n ^ 6 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = (2 * n) ^ 6 := by ring
      _ ≤ (2 * n) ^ 64 := hq
  apply (div_le_iff₀ (by positivity : 0 < (2 * n) ^ 64)).mpr
  nlinarith

omit [Fintype Ω] in
theorem congestion_error_small (m n cap : ℝ) (hn : 2 ≤ n) (hm : m ≤ n ^ 2)
    (hcap : 64 * Real.log (2 * n) ≤ cap) : m * Real.exp (-cap) < 1 / 32 := by
  calc
    m * Real.exp (-cap) ≤ n ^ 2 * Real.exp (-cap) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ ≤ n ^ 2 * (1 / (2 * n) ^ 64) :=
      mul_le_mul_of_nonneg_left
        (exponential_cap_le_inverse_power n cap (by linarith) hcap) (sq_nonneg n)
    _ = n ^ 2 / (2 * n) ^ 64 := by ring
    _ ≤ 1 / 64 := congestion_error_le_one_div_64 n (by linarith)
    _ < 1 / 32 := by norm_num

end Distribution
end FiniteProbability

namespace Flow

variable {V} [DecidableEq V] (F : Flow V)

/-- `inl v` is an active token at `v`; `inr true` is success and `inr false`
is death or an unsuccessful creation trial. -/
abbrev TokenState (V : Type*) := V ⊕ Bool

def tokenStep (u : V) : Distribution (TokenState V) where
  weight state := match state with
    | .inl v => F.transition u v
    | .inr true => F.absorb u
    | .inr false => F.kill u
  nonneg state := by
    cases state with
    | inl v => exact F.transition_nonneg u v
    | inr b => cases b; exact F.kill_nonneg u; exact F.absorb_nonneg u
  total := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [transition, absorb, kill, outflow, add_div]
    rw [Finset.sum_div]
    ring

def tokenKernel (_t : ℕ) (state : TokenState V) : Distribution (TokenState V) :=
  match state with
  | .inl v => F.tokenStep v
  | .inr b => Distribution.pure (.inr b)

def initialToken (origin : V) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Distribution (TokenState V) where
  weight state := match state with
    | .inl v => if v = origin then p else 0
    | .inr true => 0
    | .inr false => 1 - p
  nonneg state := by
    cases state with
    | inl v => dsimp; split_ifs; exact hp; norm_num
    | inr b => cases b; exact sub_nonneg.mpr hp'; norm_num
  total := by simp [Fintype.sum_sum_type]

def law (μ : Distribution (TokenState V)) (T : ℕ) : Distribution (TokenState V) :=
  μ.evolve F.tokenKernel T

theorem active_weight_bind (μ : Distribution (TokenState V)) (t : ℕ) (v : V) :
    (μ.bind (F.tokenKernel t)).weight (.inl v) =
      ∑ u, μ.weight (.inl u) * F.transition u v := by
  simp [Distribution.bind, Fintype.sum_sum_type, tokenKernel, tokenStep]

theorem success_weight_bind (μ : Distribution (TokenState V)) (t : ℕ) :
    (μ.bind (F.tokenKernel t)).weight (.inr true) =
      μ.weight (.inr true) + ∑ u, μ.weight (.inl u) * F.absorb u := by
  simp [Distribution.bind, Fintype.sum_sum_type, tokenKernel, tokenStep, add_comm]

theorem active_count_eq {I : Type*} [Fintype I]
    (μ : I → Distribution (TokenState V))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v) (T : ℕ) (v : V) :
    (∑ i, (F.law (μ i) T).weight (.inl v)) = F.mass T v := by
  induction T generalizing v with
  | zero => simpa [law, Distribution.evolve] using hinit v
  | succ T ih =>
      calc
        (∑ i, (F.law (μ i) (T + 1)).weight (.inl v))
            = ∑ i, ∑ u, (F.law (μ i) T).weight (.inl u) * F.transition u v := by
              apply Finset.sum_congr rfl
              intro i _
              exact F.active_weight_bind (F.law (μ i) T) T v
        _ = ∑ u, (∑ i, (F.law (μ i) T).weight (.inl u)) * F.transition u v := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
        _ = ∑ u, F.mass T u * F.transition u v := by simp only [ih]
        _ = F.mass (T + 1) v := rfl

theorem success_count_eq {I : Type*} [Fintype I]
    (μ : I → Distribution (TokenState V))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (hzero : ∀ i, (μ i).weight (.inr true) = 0) (T : ℕ) :
    (∑ i, (F.law (μ i) T).weight (.inr true)) = F.successes T := by
  induction T with
  | zero => simp [law, Distribution.evolve, hzero, successes, visits]
  | succ T ih =>
      calc
        (∑ i, (F.law (μ i) (T + 1)).weight (.inr true))
            = (∑ i, (F.law (μ i) T).weight (.inr true)) +
                ∑ i, ∑ u, (F.law (μ i) T).weight (.inl u) * F.absorb u := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ =>
                F.success_weight_bind (F.law (μ i) T) T
        _ = F.successes T + ∑ u, (∑ i, (F.law (μ i) T).weight (.inl u)) * F.absorb u := by
          rw [ih, Finset.sum_comm]
          simp only [Finset.sum_mul]
        _ = F.successes T + F.stepSuccesses T := by
          simp only [F.active_count_eq μ hinit, stepSuccesses]
        _ = F.successes (T + 1) := (F.successes_succ T).symm

/-- The joint law of the independent tokens after `T` steps. -/
def tokenLaw {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution (TokenState V)) (T : ℕ) : Distribution (I → TokenState V) :=
  Distribution.independent (fun i => F.law (μ i) T)

/-- The actual finite expectation of the number of successful independent
tokens agrees with the mass calculation; this is not an assumed bridge. -/
theorem expected_success_count {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution (TokenState V))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (hzero : ∀ i, (μ i).weight (.inr true) = 0) (T : ℕ) :
    (F.tokenLaw μ T).expect (fun state => ∑ i, if state i = .inr true then 1 else 0) =
      F.successes T := by
  unfold tokenLaw
  rw [Distribution.expect_independent_sum (fun i => F.law (μ i) T)
    (fun _ state => if state = .inr true then (1 : ℝ) else 0)]
  simp only [Distribution.expect_indicator_eq_weight]
  exact F.success_count_eq μ hinit hzero T

def initialTrials (r : ℕ) (hr : 0 < r) (hbound : ∀ v, F.injection v ≤ r)
    (i : V × Fin r) : Distribution (TokenState V) :=
  initialToken i.1 (F.injection i.1 / r)
    (div_nonneg (F.injection_nonneg i.1) (by positivity))
    ((div_le_one (by exact_mod_cast hr)).mpr (hbound i.1))

theorem initialTrials_active (r : ℕ) (hr : 0 < r) (hbound : ∀ v, F.injection v ≤ r)
    (v : V) :
    (∑ i : V × Fin r, (F.initialTrials r hr hbound i).weight (.inl v)) = F.injection v := by
  simp only [initialTrials, initialToken, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')

theorem initialTrials_success_zero (r : ℕ) (hr : 0 < r) (hbound : ∀ v, F.injection v ≤ r)
    (i : V × Fin r) : (F.initialTrials r hr hbound i).weight (.inr true) = 0 := rfl

/-- Appendix A.3(i), success part, for `r` actual independent Bernoulli creation
trials at each active vertex followed by the explicitly defined token chain. -/
theorem expected_created_successes_ge (r H : ℕ) (hr : 0 < r) (hH : 0 < H)
    (hbound : ∀ v, F.injection v ≤ r) (X : ℝ) (hopt : F.objective H ≤ -X / 4) :
    X / 2 ≤ (F.tokenLaw (F.initialTrials r hr hbound) (8 * H)).expect
      (fun state => ∑ i, if state i = .inr true then 1 else 0) := by
  rw [F.expected_success_count _ (F.initialTrials_active r hr hbound)
    (F.initialTrials_success_zero r hr hbound)]
  exact F.success_ge_half_comparator H hH X hopt

/-- A refinement that remembers which blue endpoint absorbs a token. -/
structure Exits (B : Type*) [Fintype B] where
  arc : V → B → ℝ
  nonneg : ∀ u b, 0 ≤ arc u b
  total : ∀ u, ∑ b, arc u b = F.sink u

namespace Exits

variable {B : Type*} [Fintype B] [DecidableEq B] {F : Flow V} (L : F.Exits B)

abbrev State (V B : Type*) := V ⊕ Option B

def vertex (v : V ⊕ B) : State V B :=
  match v with
  | .inl u => .inl u
  | .inr b => .inr (some b)

def step (u : V) : Distribution (State V B) where
  weight state := match state with
    | .inl v => F.transition u v
    | .inr (some b) => L.arc u b / F.capacity u
    | .inr none => F.kill u
  nonneg state := by
    cases state with
    | inl v => exact F.transition_nonneg u v
    | inr ob => cases ob with
      | none => exact F.kill_nonneg u
      | some b => exact div_nonneg (L.nonneg u b) (F.capacity_nonneg u)
  total := by
    simp only [Fintype.sum_sum_type, Fintype.sum_option]
    rw [← Finset.sum_div, L.total]
    simp only [transition, kill, outflow, add_div, Finset.sum_div]
    ring

def kernel (_t : ℕ) (state : State V B) : Distribution (State V B) :=
  match state with
  | .inl u => L.step u
  | .inr b => Distribution.pure (.inr b)

def law (μ : Distribution (State V B)) (T : ℕ) : Distribution (State V B) :=
  μ.evolve L.kernel T

def traces (μ : Distribution (State V B)) (T : ℕ) :
    Distribution (Fin (T + 1) → State V B) := μ.trajectories L.kernel T

def forget (state : State V B) : TokenState V :=
  match state with
  | .inl v => .inl v
  | .inr none => .inr false
  | .inr (some _) => .inr true

def isSuccess (state : State V B) : Bool :=
  match state with
  | .inl _ => false
  | .inr none => false
  | .inr (some _) => true

omit [Fintype V] [Fintype B] in
@[simp] theorem forget_active_indicator (state : State V B) (v : V) :
    (if forget state = .inl v then (1 : ℝ) else 0) = (if state = .inl v then 1 else 0) := by
  cases state with
  | inl u => simp [forget]
  | inr b => cases b <;> simp [forget]

omit [Fintype V] [Fintype B] [DecidableEq B] in
@[simp] theorem forget_success_indicator (state : State V B) :
    (if forget state = .inr true then (1 : ℝ) else 0) = (if isSuccess state then 1 else 0) := by
  cases state with
  | inl u => rfl
  | inr b => cases b <;> rfl

omit [DecidableEq V] [DecidableEq B] in
theorem forget_kernel_expectation (t : ℕ) (state : State V B) (f : TokenState V → ℝ) :
    (L.kernel t state).expect (fun w => f (forget w)) =
      (F.tokenKernel t (forget state)).expect f := by
  cases state with
  | inl u =>
      simp only [kernel, tokenKernel, Distribution.expect, step, tokenStep, forget,
        Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
      rw [← Finset.sum_mul, ← Finset.sum_div, L.total]
      simp only [absorb]
      ring
  | inr b => cases b <;> simp [kernel, tokenKernel, forget, Distribution.expect_pure]

omit [DecidableEq V] [DecidableEq B] in
/-- Forgetting the blue endpoint gives exactly the coarse token law already
used to prove the success estimate. -/
theorem forget_evolve_expectation (μ : Distribution (State V B)) (T : ℕ)
    (f : TokenState V → ℝ) :
    (L.law μ T).expect (fun w => f (forget w)) =
      (F.law (μ.map forget) T).expect f := by
  induction T generalizing f with
  | zero => simp [law, Flow.law, Distribution.evolve, Distribution.expect_map]
  | succ T ih =>
      change ((L.law μ T).bind (L.kernel T)).expect (fun w => f (forget w)) =
        ((F.law (μ.map forget) T).bind (F.tokenKernel T)).expect f
      rw [Distribution.expect_bind, Distribution.expect_bind]
      simp_rw [L.forget_kernel_expectation]
      exact ih (fun w => (F.tokenKernel T w).expect f)

theorem map_forget_active (μ : Distribution (State V B)) (v : V) :
    (μ.map forget).weight (.inl v) = μ.weight (.inl v) := by
  calc
    (μ.map forget).weight (.inl v) =
        (μ.map forget).expect (fun w => if w = .inl v then 1 else 0) :=
          (Distribution.expect_indicator_eq_weight _ _).symm
    _ = μ.expect (fun w => if forget w = .inl v then 1 else 0) := μ.expect_map _ _
    _ = μ.weight (.inl v) := by
      simp only [forget_active_indicator, Distribution.expect_indicator_eq_weight]

omit [DecidableEq B] in
theorem success_expectation (μ : Distribution (State V B)) (T : ℕ) :
    (L.law μ T).expect (fun w => if isSuccess w then 1 else 0) =
      (F.law (μ.map forget) T).weight (.inr true) := by
  have h := L.forget_evolve_expectation μ T (fun w => if w = .inr true then 1 else 0)
  simpa only [forget_success_indicator, Distribution.expect_indicator_eq_weight] using h

/-- The expected number of successes in the labelled independent trajectory
model, with its blue endpoints intact. -/
theorem expected_trace_successes {I : Type*} [Fintype I] [DecidableEq I]
    (μ : I → Distribution (State V B))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (hzero : ∀ i, ((μ i).map forget).weight (.inr true) = 0) (T : ℕ) :
    (Distribution.independent (fun i => L.traces (μ i) T)).expect
      (fun trace => ∑ i, if isSuccess (trace i (Fin.last T)) then 1 else 0) = F.successes T := by
  rw [Distribution.expect_independent_sum (fun i => L.traces (μ i) T)
    (fun _ trace => if isSuccess (trace (Fin.last T)) then (1 : ℝ) else 0)]
  have hlast (i : I) : (L.traces (μ i) T).expect
      (fun trace => if isSuccess (trace (Fin.last T)) then (1 : ℝ) else 0) =
      (F.law ((μ i).map forget) T).weight (.inr true) := by
    rw [traces, (μ i).trajectory_last L.kernel T
      (fun w => if isSuccess w then (1 : ℝ) else 0)]
    exact L.success_expectation (μ i) T
  simp_rw [hlast]
  apply F.success_count_eq (fun i => (μ i).map forget) _ hzero
  intro v
  simp_rw [map_forget_active]
  exact hinit v

def initialToken (origin : V) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Distribution (State V B) where
  weight state := match state with
    | .inl v => if v = origin then p else 0
    | .inr (some _) => 0
    | .inr none => 1 - p
  nonneg state := by
    cases state with
    | inl v => dsimp; split_ifs; exact hp; norm_num
    | inr b => cases b; exact sub_nonneg.mpr hp'; exact le_rfl
  total := by simp [Fintype.sum_sum_type, Fintype.sum_option]

def initialTrials (r : ℕ) (hr : 0 < r) (hbound : ∀ v, F.injection v ≤ r)
    (i : V × Fin r) : Distribution (State V B) :=
  initialToken i.1 (F.injection i.1 / r)
    (div_nonneg (F.injection_nonneg i.1) (by positivity))
    ((div_le_one (by exact_mod_cast hr)).mpr (hbound i.1))

omit [DecidableEq B] in
theorem initialTrials_active (r : ℕ) (hr : 0 < r) (hbound : ∀ v, F.injection v ≤ r) (v : V) :
    (∑ i : V × Fin r, (initialTrials (B := B) r hr hbound i).weight (.inl v)) = F.injection v := by
  simp only [initialTrials, initialToken, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')

omit [DecidableEq B] in
theorem initialTrials_success_zero (r : ℕ) (hr : 0 < r) (hbound : ∀ v, F.injection v ≤ r)
    (i : V × Fin r) : ((initialTrials (B := B) r hr hbound i).map forget).weight (.inr true) = 0 := by
  rw [← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
  simp [Distribution.expect, initialTrials, initialToken, forget, Fintype.sum_sum_type,
    Fintype.sum_option]

theorem expected_trial_trace_successes_ge (r H : ℕ) (hr : 0 < r) (hH : 0 < H)
    (hbound : ∀ v, F.injection v ≤ r) (X : ℝ) (hopt : F.objective H ≤ -X / 4) :
    X / 2 ≤ (Distribution.independent
      (fun i => L.traces (initialTrials r hr hbound i) (8 * H))).expect
      (fun trace => ∑ i, if isSuccess (trace i (Fin.last (8 * H))) then 1 else 0) := by
  rw [L.expected_trace_successes _ (initialTrials_active r hr hbound)
    (initialTrials_success_zero r hr hbound)]
  exact F.success_ge_half_comparator H hH X hopt

/-- Only the designated origins perform creation trials. Vertices outside
their image have zero injection; they still remain available as transit nodes. -/
def initialTrialsAt {O : Type*} (origin : O → V) (r : ℕ) (hr : 0 < r)
    (hbound : ∀ v, F.injection v ≤ r) (i : O × Fin r) : Distribution (State V B) :=
  initialToken (origin i.1) (F.injection (origin i.1) / r)
    (div_nonneg (F.injection_nonneg _) (by positivity))
    ((div_le_one (by exact_mod_cast hr)).mpr (hbound _))

omit [DecidableEq B] in
theorem initialTrialsAt_active {O : Type*} [Fintype O] (origin : O → V)
    (hinjective : Function.Injective origin) (r : ℕ) (hr : 0 < r)
    (hbound : ∀ v, F.injection v ≤ r)
    (hsupport : ∀ v, (¬ ∃ o, origin o = v) → F.injection v = 0) (v : V) :
    (∑ i : O × Fin r, (initialTrialsAt (B := B) origin r hr hbound i).weight (.inl v)) =
      F.injection v := by
  classical
  simp only [initialTrialsAt, initialToken, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
  simp_rw [mul_div_cancel₀ _ (by exact_mod_cast hr.ne' : (r : ℝ) ≠ 0)]
  by_cases hv : ∃ o, origin o = v
  · obtain ⟨o, rfl⟩ := hv
    simp [hinjective.eq_iff]
  · rw [hsupport v hv]
    apply Finset.sum_eq_zero
    intro o _
    have hneq : v ≠ origin o := fun h => hv ⟨o, h.symm⟩
    simp only [hneq, if_false]

omit [DecidableEq B] in
theorem initialTrialsAt_success_zero {O : Type*} (origin : O → V) (r : ℕ) (hr : 0 < r)
    (hbound : ∀ v, F.injection v ≤ r) (i : O × Fin r) :
    ((initialTrialsAt (B := B) origin r hr hbound i).map forget).weight (.inr true) = 0 := by
  rw [← Distribution.expect_indicator_eq_weight, Distribution.expect_map]
  simp [Distribution.expect, initialTrialsAt, initialToken, forget, Fintype.sum_sum_type,
    Fintype.sum_option]

def originSuccesses {O : Type*} (r T : ℕ)
    (trace : O × Fin r → Fin (T + 1) → State V B) (o : O) : ℝ :=
  ∑ j : Fin r, if isSuccess (trace (o, j) (Fin.last T)) then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] in
theorem originSuccesses_le {O : Type*} (r T : ℕ)
    (trace : O × Fin r → Fin (T + 1) → State V B) (o : O) :
    originSuccesses r T trace o ≤ r := by
  calc
    originSuccesses r T trace o ≤ ∑ _j : Fin r, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
    _ = r := by simp

theorem expected_trial_origin_successes {O : Type*} [Fintype O] [DecidableEq O]
    (origin : O → V) (hinjective : Function.Injective origin) (r T : ℕ) (hr : 0 < r)
    (hbound : ∀ v, F.injection v ≤ r)
    (hsupport : ∀ v, (¬ ∃ o, origin o = v) → F.injection v = 0) :
    (Distribution.independent
      (fun i => L.traces (initialTrialsAt origin r hr hbound i) T)).expect
      (fun trace => ∑ o : O, originSuccesses r T trace o) = F.successes T := by
  have hp (trace : O × Fin r → Fin (T + 1) → State V B) :
      (∑ o : O, originSuccesses r T trace o) =
      ∑ i : O × Fin r, if isSuccess (trace i (Fin.last T)) then (1 : ℝ) else 0 := by
    simp only [originSuccesses, Fintype.sum_prod_type]
  simp_rw [hp]
  exact L.expected_trace_successes _ (initialTrialsAt_active origin hinjective r hr hbound hsupport)
    (initialTrialsAt_success_zero origin r hr hbound) T

def directedArc (a b : V ⊕ B) : ℝ :=
  match a, b with
  | .inl u, .inl v => F.arc u v
  | .inl u, .inr v => L.arc u v
  | .inr _, _ => 0

omit [Fintype V] [DecidableEq V] [DecidableEq B] in
theorem directedArc_nonneg (a b : V ⊕ B) : 0 ≤ L.directedArc a b := by
  cases a with
  | inl u => cases b with
    | inl v => exact F.arc_nonneg u v
    | inr v => exact L.nonneg u v
  | inr u => exact le_rfl

theorem active_weight_bind (μ : Distribution (State V B)) (t : ℕ) (v : V) :
    (μ.bind (L.kernel t)).weight (.inl v) =
      ∑ u, μ.weight (.inl u) * F.transition u v := by
  simp [Distribution.bind, Fintype.sum_sum_type, Fintype.sum_option, kernel, step]

theorem active_count_eq {I : Type*} [Fintype I]
    (μ : I → Distribution (State V B))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v) (T : ℕ) (v : V) :
    (∑ i, (L.law (μ i) T).weight (.inl v)) = F.mass T v := by
  induction T generalizing v with
  | zero => simpa [law, Distribution.evolve] using hinit v
  | succ T ih =>
      calc
        (∑ i, (L.law (μ i) (T + 1)).weight (.inl v))
            = ∑ i, ∑ u, (L.law (μ i) T).weight (.inl u) * F.transition u v := by
              exact Finset.sum_congr rfl fun i _ =>
                L.active_weight_bind (L.law (μ i) T) T v
        _ = ∑ u, (∑ i, (L.law (μ i) T).weight (.inl u)) * F.transition u v := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
        _ = ∑ u, F.mass T u * F.transition u v := by simp only [ih]
        _ = F.mass (T + 1) v := rfl

omit [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] in
theorem vertex_injective : Function.Injective (vertex (V := V) (B := B)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [vertex]

theorem transition_probability (μ : Distribution (State V B)) (T : ℕ) (t : Fin T)
    (a b : V ⊕ B) :
    (L.traces μ T).expect (fun trace =>
      if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then 1 else 0) =
      (L.law μ t.val).weight (vertex a) * (L.kernel t.val (vertex a)).weight (vertex b) :=
  μ.trajectory_transition_probability L.kernel T t (vertex a) (vertex b)

/-- The expected total number of directed crossings by all tokens is bounded
by the corresponding arc value, now for actual finite labelled trajectories. -/
theorem directed_crossings_le {I : Type*} [Fintype I]
    (μ : I → Distribution (State V B))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (T : ℕ) (a b : V ⊕ B) (hab : a ≠ b) :
    (∑ i, (L.traces (μ i) T).expect (fun trace =>
      ∑ t : Fin T, if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then 1 else 0))
      ≤ L.directedArc a b := by
  simp_rw [Distribution.expect_sum]
  rw [Finset.sum_comm]
  simp_rw [L.transition_probability]
  cases a with
  | inl u =>
      cases b with
      | inl v =>
          simp only [vertex, kernel, step, directedArc]
          simp_rw [← Finset.sum_mul, L.active_count_eq μ hinit]
          rw [Fin.sum_univ_eq_sum_range (fun t => F.mass t u) T]
          exact F.crossings_le T u v
      | inr v =>
          simp only [vertex, kernel, step, directedArc]
          simp_rw [← Finset.sum_mul, L.active_count_eq μ hinit]
          rw [Fin.sum_univ_eq_sum_range (fun t => F.mass t u) T]
          exact scaled_le (F.visits_le_capacity T u) (F.capacity_nonneg u) (L.nonneg u v)
  | inr u =>
      have hvertex : vertex b ≠ (vertex (.inr u) : State V B) := by
        intro h
        exact hab ((vertex_injective h).symm)
      dsimp only [vertex] at hvertex
      simp [vertex, kernel, Distribution.pure_weight, hvertex, directedArc]

/-- A token uses an undirected edge if either orientation occurs at some time. -/
def usesEdge (T : ℕ) (a b : V ⊕ B) (trace : Fin (T + 1) → State V B) : Bool :=
  decide (∃ t : Fin T,
    (trace t.castSucc = vertex a ∧ trace t.succ = vertex b) ∨
    (trace t.castSucc = vertex b ∧ trace t.succ = vertex a))

omit [Fintype V] [Fintype B] in
theorem usesEdge_indicator_le_crossings (T : ℕ) (a b : V ⊕ B)
    (trace : Fin (T + 1) → State V B) :
    (if usesEdge T a b trace then (1 : ℝ) else 0) ≤
      (∑ t : Fin T, if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then 1 else 0) +
      (∑ t : Fin T, if trace t.castSucc = vertex b ∧ trace t.succ = vertex a then 1 else 0) := by
  unfold usesEdge
  simp only [decide_eq_true_eq]
  by_cases h : ∃ t : Fin T,
      (trace t.castSucc = vertex a ∧ trace t.succ = vertex b) ∨
      (trace t.castSucc = vertex b ∧ trace t.succ = vertex a)
  · simp only [h, if_true]
    obtain ⟨t, ht⟩ := h
    have h₁ : 0 ≤ ∑ t : Fin T, if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have h₂ : 0 ≤ ∑ t : Fin T, if trace t.castSucc = vertex b ∧ trace t.succ = vertex a then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    rcases ht with ht | ht
    · have hs := Finset.single_le_sum
        (f := fun t : Fin T => if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then (1 : ℝ) else 0)
        (fun _ _ => by dsimp only; split_ifs <;> norm_num) (Finset.mem_univ t)
      simp only [ht, true_and, if_true] at hs
      linarith
    · have hs := Finset.single_le_sum
        (f := fun t : Fin T => if trace t.castSucc = vertex b ∧ trace t.succ = vertex a then (1 : ℝ) else 0)
        (fun _ _ => by dsimp only; split_ifs <;> norm_num) (Finset.mem_univ t)
      simp only [ht, true_and, if_true] at hs
      linarith
  · simp only [h, if_false]
    apply add_nonneg <;> exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem distinct_tokens_mean_le {I : Type*} [Fintype I]
    (μ : I → Distribution (State V B))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (T : ℕ) (a b : V ⊕ B) (hab : a ≠ b) :
    (∑ i, (L.traces (μ i) T).expect (fun trace => if usesEdge T a b trace then 1 else 0))
      ≤ L.directedArc a b + L.directedArc b a := by
  calc
    (∑ i, (L.traces (μ i) T).expect (fun trace => if usesEdge T a b trace then 1 else 0))
        ≤ ∑ i, (L.traces (μ i) T).expect (fun trace =>
          (∑ t : Fin T, if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then 1 else 0) +
          (∑ t : Fin T, if trace t.castSucc = vertex b ∧ trace t.succ = vertex a then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => (L.traces (μ i) T).expect_mono
              (usesEdge_indicator_le_crossings T a b)
    _ = (∑ i, (L.traces (μ i) T).expect (fun trace =>
          ∑ t : Fin T, if trace t.castSucc = vertex a ∧ trace t.succ = vertex b then 1 else 0)) +
        (∑ i, (L.traces (μ i) T).expect (fun trace =>
          ∑ t : Fin T, if trace t.castSucc = vertex b ∧ trace t.succ = vertex a then 1 else 0)) := by
            simp only [Distribution.expect_add, Finset.sum_add_distrib]
    _ ≤ L.directedArc a b + L.directedArc b a :=
      add_le_add (L.directed_crossings_le μ hinit T a b hab)
        (L.directed_crossings_le μ hinit T b a hab.symm)

/-- The probability that any edge is used by more than `cap` distinct tokens,
for the actual independent trajectories. -/
theorem congestion_bound {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    (μ : I → Distribution (State V B))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (T : ℕ) (left right : E → V ⊕ B) (hdistinct : ∀ e, left e ≠ right e)
    (hcap : ∀ e, L.directedArc (left e) (right e) + L.directedArc (right e) (left e) ≤ 8)
    (cap : ℝ) (hthreshold : 8 * (Real.exp 2 - 1) ≤ cap) :
    (Distribution.independent (fun i => L.traces (μ i) T)).expect (fun traces =>
      if ∃ e, cap < (∑ i, if usesEdge T (left e) (right e) (traces i) then 1 else 0)
        then 1 else 0) ≤ Fintype.card E * Real.exp (-cap) := by
  apply Distribution.congestion_union_bound (fun i => L.traces (μ i) T)
    (fun e _ => usesEdge T (left e) (right e)) cap _ hthreshold
  intro e
  exact (L.distinct_tokens_mean_le μ hinit T (left e) (right e) (hdistinct e)).trans (hcap e)

theorem congestion_probability_small {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    (μ : I → Distribution (State V B))
    (hinit : ∀ v, ∑ i, (μ i).weight (.inl v) = F.injection v)
    (T : ℕ) (left right : E → V ⊕ B) (hdistinct : ∀ e, left e ≠ right e)
    (hcap : ∀ e, L.directedArc (left e) (right e) + L.directedArc (right e) (left e) ≤ 8)
    (n cap : ℝ) (hn : 2 ≤ n) (hedges : (Fintype.card E : ℝ) ≤ n ^ 2)
    (hthreshold : 64 * Real.log (2 * n) ≤ cap) :
    (Distribution.independent (fun i => L.traces (μ i) T)).expect (fun traces =>
      if ∃ e, cap < (∑ i, if usesEdge T (left e) (right e) (traces i) then 1 else 0)
        then 1 else 0) < 1 / 32 :=
  (L.congestion_bound μ hinit T left right hdistinct hcap cap
    (Distribution.logarithmic_cap_suffices n cap hn hthreshold)).trans_lt
      (Distribution.congestion_error_small _ n cap hn hedges hthreshold)

end Exits

end Flow

namespace Coloring

variable {V} [DecidableEq V]

/-- Every non-source vertex receives an independent fair color.  `true` is red. -/
def fair : Distribution (V → Bool) :=
  Distribution.independent (fun _ : V => Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num))

/-- A selected incidence survives if its origin is red and its other endpoint
is blue. `none` represents the permanently blue source. -/
def retained (color : V → Bool) (origin : V) (endpoint : Option V) : ℝ :=
  (if color origin then 1 else 0) *
    match endpoint with
    | none => 1
    | some v => if color v then 0 else 1

theorem expected_retained (origin : V) (endpoint : Option V)
    (hdistinct : ∀ v, endpoint = some v → origin ≠ v) :
    (1 / 4 : ℝ) ≤ (fair (V := V)).expect (fun color => retained color origin endpoint) := by
  cases endpoint with
  | none =>
      have h := Distribution.expect_independent_coordinate
        (fun _ : V => Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num))
        origin (fun b => if b then (1 : ℝ) else 0)
      norm_num at h
      simpa [fair, retained] using h.ge.trans' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  | some v =>
      have h := Distribution.expect_independent_pair
        (fun _ : V => Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num))
        origin v (hdistinct v rfl)
        (fun b => if b then (1 : ℝ) else 0) (fun b => if b then (0 : ℝ) else 1)
      norm_num at h
      exact le_of_eq (by simpa [fair, retained] using h.symm)

/-- The expected comparator size from coloring `r` selected incidences at every
non-source vertex. This is Equation (7) in Appendix A.4. -/
theorem expected_comparator (r : ℕ) (endpoint : V × Fin r → Option V)
    (hdistinct : ∀ i v, endpoint i = some v → i.1 ≠ v) :
    (r : ℝ) * Fintype.card V / 4 ≤
      (fair (V := V)).expect (fun color => ∑ i : V × Fin r, retained color i.1 (endpoint i)) := by
  rw [Distribution.expect_sum]
  have h : (∑ _i : V × Fin r, (1 / 4 : ℝ)) ≤
      ∑ i : V × Fin r, (fair (V := V)).expect (fun color => retained color i.1 (endpoint i)) :=
    Finset.sum_le_sum fun i _ => expected_retained i.1 (endpoint i) (hdistinct i)
  simpa [Fintype.card_prod, mul_comm, div_eq_mul_inv, mul_assoc] using h

end Coloring

section Packets

/-- The natural-number packet budget used in Lemma A.5. -/
theorem packet_budget {k r paths tau : ℕ} (hk : k ≤ r * tau)
    (hp : r ≤ 16 * paths) : k ≤ paths * (16 * tau) := by
  calc
    k ≤ r * tau := hk
    _ ≤ (16 * paths) * tau := Nat.mul_le_mul_right tau hp
    _ = paths * (16 * tau) := by ring

theorem packets_per_path_le {k r paths tau : ℕ} (hpaths : 0 < paths)
    (hk : k ≤ r * tau) (hp : r ≤ 16 * paths) : k ⌈/⌉ paths ≤ 16 * tau := by
  exact (ceilDiv_le_iff_le_mul hpaths).mpr (packet_budget hk hp)

/-- Each positive packet index has a path index in `1,...,paths` and a unique
round number in its arithmetic progression. -/
theorem packet_partition (paths packet : ℕ) (hpaths : 0 < paths) (hpacket : 0 < packet) :
    ∃ j t : ℕ, 1 ≤ j ∧ j ≤ paths ∧ packet = j + t * paths := by
  refine ⟨(packet - 1) % paths + 1, (packet - 1) / paths, by omega, ?_, ?_⟩
  · have h := Nat.mod_lt (packet - 1) hpaths
    omega
  · have h := Nat.mod_add_div (packet - 1) paths
    rw [Nat.mul_comm paths] at h
    omega

theorem packet_partition_unique {paths packet j₁ j₂ t₁ t₂ : ℕ}
    (hpaths : 0 < paths) (hj₁ : 1 ≤ j₁ ∧ j₁ ≤ paths) (hj₂ : 1 ≤ j₂ ∧ j₂ ≤ paths)
    (h₁ : packet = j₁ + t₁ * paths) (h₂ : packet = j₂ + t₂ * paths) :
    j₁ = j₂ ∧ t₁ = t₂ := by
  have hmod₁ : (packet - 1) % paths = j₁ - 1 := by
    have heq : packet - 1 = (j₁ - 1) + t₁ * paths := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hmod₂ : (packet - 1) % paths = j₂ - 1 := by
    have heq : packet - 1 = (j₂ - 1) + t₂ * paths := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hj : j₁ = j₂ := by omega
  refine ⟨hj, ?_⟩
  have hm : t₁ * paths = t₂ * paths := by omega
  exact Nat.eq_of_mul_eq_mul_right hpaths hm

end Packets

end
end Congest.Sampling
