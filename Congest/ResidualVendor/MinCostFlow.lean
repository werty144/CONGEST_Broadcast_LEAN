/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Mathlib.Tactic
import Congest.ResidualVendor.Potential


-- upstream: candidate


/-!
# Minimum-Cost Flows and Klein's Negative-Cycle Optimality Theorem

Formalizes minimum-cost integral network flows over arbitrary vertex balances, **Klein's
negative-cycle optimality theorem** and complementary slackness characterization ([Klein1967],
pp. 205–220, locator not re-verified against primary PDF; [Schrijver2003], Chapter 12, locator not
re-verified against primary PDF), and executable cycle-canceling algorithms.

## Model and source mapping

* **Capacitated cost networks (`CostNetwork V W`):** finite vertex type `V`, nonnegative integral
  arc capacities `cap : V → V → ℕ`, per-unit arc costs `cost : V → V → W` in a linearly ordered
  additive commutative group `W` (e.g., `ℤ`, `ℚ`, or `ℝ`), and net vertex supply balances
  `balance : V → ℤ` (`balance = 0` for circulations, `±val` at `s, t` for fixed-value `s`–`t`
  flows). Antiparallel arcs `(u, v)` and `(v, u)` with distinct costs (`cost u v ≠ -cost v u`) and
  self-loops `(v, v)` are supported directly.
* **Feasible flows (`CostNetwork.Flow`):** integral flows `0 ≤ f u v ≤ M.cap u v` satisfying exact
  balance `∑ w, f v w - ∑ u, f u v = M.balance v` at every vertex `v`.
* **Residual steps (`ResArc V`):** because antiparallel arcs may carry independent costs, residual
  steps distinguish forward increments `(u, v, true)` (`f u v < cap u v`, residual cost `+cost u v`)
  from backward cancellations `(u, v, false)` (`0 < f v u`, residual cost `-cost v u`).
* **Complementary slackness (`CompSlackness`):** node potentials `π : V → W` satisfying
  `f u v < cap u v → 0 ≤ cost u v + π u - π v` and `0 < f u v → cost u v + π u - π v ≤ 0`.
* **Source comparison:** [Klein1967], pp. 205–220 gives the negative-cycle optimality theorem and
  primal cycle-canceling algorithm; [Schrijver2003], Chapter 12 develops the complementary slackness
  and cycle-canceling characterizations over arbitrary vertex supply balances.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.CostNetwork`, `CostNetwork.Flow`,
  `CostNetwork.Flow.totalCost`, `CostNetwork.Flow.IsMinCost`: minimum-cost flow networks,
  feasible flows, total cost, and optimality.
* `Cslib.Algorithms.Lean.MaxFlow.ResArc`, `CostNetwork.resCost`, `CostNetwork.walkCost`,
  `CostNetwork.Flow.resCap`, `CostNetwork.Flow.IsResWalk`, `CostNetwork.Flow.IsResCycle`,
  `CostNetwork.Flow.cycleBottleneck`, `CostNetwork.Flow.cancelCycle`,
  `CostNetwork.CompSlackness`: residual network, cycle cancellation, and potentials.
* `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.findNegCycleOrPotential`,
  `CostNetwork.CycleCancelOutput`, `CostNetwork.cycleCancelLoop`,
  `CostNetwork.cycleCancelInt`: residual negative-cycle / potential finder (instantiating
  `Cslib.Algorithms.ShortestPaths.ArcGraph.findNegCycleOrPotential`) and executable
  cycle-canceling solver.
* `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.ofNetwork`, `Network.Flow.flowCost`,
  `Network.Flow.IsMinCostOfValue`, `Cslib.Algorithms.Lean.MaxFlow.MinCostMaxFlowOutput`,
  `Cslib.Algorithms.Lean.MaxFlow.minCostMaxFlow`: bridge to `s`–`t` flows and executable
  minimum-cost maximum-flow solver over `Fin n`.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.isMinCost_iff_not_exists_negCycle`: **Klein's
  negative-cycle criterion** ([Klein1967], locator not re-verified against primary PDF): a feasible
  flow has minimum cost iff its residual network contains no negative simple cycle.
* `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.isMinCost_iff_exists_compSlackness`:
  **complementary slackness theorem** ([Schrijver2003], Chapter 12, locator not re-verified against
  primary PDF): a feasible flow has minimum cost iff it admits complementary-slackness potentials.
* `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.cycleCancelInt_correct`,
  `CostNetwork.exists_isMinCost_of_feasible`: correctness and pseudo-polynomial termination of
  integral cycle canceling (`≤ 2 * absCostBound` cancellations), and existence of optimal flows
  for arbitrary linearly ordered group costs `W`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.isMinCostOfValue_iff_not_exists_negCycle`,
  `Network.Flow.isMinCostOfValue_iff_exists_compSlackness`,
  `Cslib.Algorithms.Lean.MaxFlow.minCostMaxFlow_correct`: exact specializations to fixed-value
  `s`–`t` flows and minimum-cost maximum flows.

## Cost model and scope

* `CostNetwork.cycleCancelInt` cancels an arbitrary Bellman–Ford negative residual cycle per
  iteration and proves a pseudo-polynomial cancellation bound (`≤ 2 * absCostBound M vs`) rather
  than minimum-mean cycle canceling or Word-RAM machine time.

## References

* [M. Klein, *A Primal Method for Minimal Cost Flows with Applications to the Assignment and
  Transportation Problems*][Klein1967]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
-/


namespace Cslib.Algorithms.Lean.MaxFlow

open Finset Cslib.Algorithms.ShortestPaths

/-! ### Cost networks, feasible flows, and residual arcs -/

/-- A directed capacitated network with arc costs in `W` and vertex net-supply balances:
positive `balance v` is a supply, negative is a demand, and `balance = 0` is a circulation. -/
structure CostNetwork (V : Type*) (W : Type*) where
  /-- Nonnegative integral capacity of each directed arc `(u, v)`. -/
  cap : V → V → ℕ
  /-- Per-unit cost of flow on directed arc `(u, v)`. -/
  cost : V → V → W
  /-- Required net outflow `∑ w, f v w - ∑ u, f u v` at each vertex `v`. -/
  balance : V → ℤ

/-- A directed step in the residual network: `isFwd = true` increases flow on `(src, dst)`
and `isFwd = false` decreases flow on `(dst, src)`. -/
structure ResArc (V : Type*) where
  /-- Tail vertex of the residual step. -/
  src : V
  /-- Head vertex of the residual step. -/
  dst : V
  /-- `true` for a forward step `(src, dst)`; `false` for canceling reverse arc `(dst, src)`. -/
  isFwd : Bool
  deriving DecidableEq

namespace CostNetwork

section Core

variable {V : Type*} {W : Type*}

/-- A feasible integral flow on `M`: bounded by `M.cap` and matching `M.balance` at every
vertex. -/
@[ext]
structure Flow [Fintype V] (M : CostNetwork V W) where
  /-- Integral flow assigned to each directed arc `(u, v)`. -/
  toFun : V → V → ℕ
  /-- Capacity bound on every directed arc. -/
  le_cap : ∀ u v, toFun u v ≤ M.cap u v
  /-- Exact vertex net-outflow conservation against `M.balance`. -/
  balance_eq : ∀ v, (∑ w, (toFun v w : ℤ)) - (∑ u, (toFun u v : ℤ)) = M.balance v

instance [Fintype V] (M : CostNetwork V W) : CoeFun M.Flow (fun _ => V → V → ℕ) :=
  ⟨Flow.toFun⟩

/-- Zero circulation on a network whose vertex balances all vanish. -/
def Flow.zero [Fintype V] (M : CostNetwork V W) (h0 : ∀ v, M.balance v = 0) :
    M.Flow where
  toFun _ _ := 0
  le_cap _ _ := Nat.zero_le _
  balance_eq v := by simp [h0 v]

/-- Residual cost of a step `a : ResArc V`: `cost u v` forward, `-cost v u` backward. -/
def resCost [Neg W] (M : CostNetwork V W) (a : ResArc V) : W :=
  if a.isFwd then M.cost a.src a.dst else -M.cost a.dst a.src

/-- Uniform bound on integer arc-cost magnitudes transfers to residual arc costs. -/
theorem resCost_natAbs_le (M : CostNetwork V ℤ) {B : ℕ}
    (hB : ∀ u v, (M.cost u v).natAbs ≤ B) (a : ResArc V) :
    (M.resCost a).natAbs ≤ B := by
  rcases a with ⟨u, v, b⟩
  cases b
  · simpa only [resCost, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] using hB v u
  · simpa only [resCost, ↓reduceIte] using hB u v

private abbrev resGraph [Neg W] (M : CostNetwork V W) : ArcGraph V (ResArc V) W :=
  ⟨ResArc.src, ResArc.dst, M.resCost⟩

/-- Total cost of an arc list in the residual network. -/
def walkCost [AddCommGroup W] (M : CostNetwork V W) (arcs : List (ResArc V)) : W :=
  (arcs.map M.resCost).sum

@[simp] theorem walkCost_nil [AddCommGroup W] (M : CostNetwork V W) :
    M.walkCost [] = 0 := rfl

@[simp] theorem walkCost_cons [AddCommGroup W] (M : CostNetwork V W) (a : ResArc V)
    (as : List (ResArc V)) : M.walkCost (a :: as) = M.resCost a + M.walkCost as := by
  simp [walkCost]

@[simp] theorem walkCost_append [AddCommGroup W] (M : CostNetwork V W)
    (as bs : List (ResArc V)) :
    M.walkCost (as ++ bs) = M.walkCost as + M.walkCost bs := by
  simp [walkCost]

variable [Fintype V] {M : CostNetwork V W}

/-- Total cost `∑ u, ∑ v, f u v • M.cost u v` of a feasible flow `f`. -/
def Flow.totalCost [AddCommMonoid W] (f : M.Flow) : W :=
  ∑ u, ∑ v, f u v • M.cost u v

/-- `f` is a minimum-cost feasible flow on `M`. -/
def Flow.IsMinCost [AddCommMonoid W] [LE W] (f : M.Flow) : Prop :=
  ∀ g : M.Flow, f.totalCost ≤ g.totalCost

/-- Residual capacity of step `a : ResArc V` with respect to `f`. -/
def Flow.resCap (f : M.Flow) (a : ResArc V) : ℕ :=
  if a.isFwd then M.cap a.src a.dst - f a.src a.dst else f a.dst a.src

/-- Walk predicate in `f`'s residual network. -/
def Flow.IsResWalk (f : M.Flow) : V → V → List (ResArc V) → Prop
  | u, v, [] => u = v
  | u, v, a :: rest => a.src = u ∧ 0 < f.resCap a ∧ f.IsResWalk a.dst v rest

private theorem isWalk_arcGraph_iff {W' : Type*} {w : ResArc V → W'} (f : M.Flow) {u v : V} :
    ∀ {arcs : List (ResArc V)},
      (ArcGraph.mk ResArc.src ResArc.dst w).IsWalk (fun a => 0 < f.resCap a) u v arcs ↔
        f.IsResWalk u v arcs
  | [] => Iff.rfl
  | _ :: _ => by
    simp only [ArcGraph.IsWalk, Flow.IsResWalk, isWalk_arcGraph_iff]

/-- `arcs` is a nonempty simple directed cycle in `f`'s residual network (distinct start
vertices, allowing self-loops `[⟨v, v, b⟩]` and 2-cycles `[⟨u, v, b₁⟩, ⟨v, u, b₂⟩]`). -/
def Flow.IsResCycle (f : M.Flow) : List (ResArc V) → Prop
  | [] => False
  | a :: rest => f.IsResWalk a.src a.src (a :: rest) ∧ ((a :: rest).map ResArc.src).Nodup

private theorem isSimpleCycle_arcGraph_iff {W' : Type*} {w : ResArc V → W'} (f : M.Flow)
    {arcs : List (ResArc V)} :
    (ArcGraph.mk ResArc.src ResArc.dst w).IsSimpleCycle (fun a => 0 < f.resCap a) arcs ↔
      f.IsResCycle arcs := by
  cases arcs with
  | nil => exact Iff.rfl
  | cons a rest =>
    simp only [ArcGraph.IsSimpleCycle, Flow.IsResCycle, isWalk_arcGraph_iff]

instance instDecidableIsResWalk [DecidableEq V] (f : M.Flow) (u v : V) :
    ∀ arcs : List (ResArc V), Decidable (f.IsResWalk u v arcs)
  | [] => inferInstanceAs (Decidable (u = v))
  | a :: rest =>
    let _ := instDecidableIsResWalk f a.dst v rest
    inferInstanceAs (Decidable (a.src = u ∧ 0 < f.resCap a ∧ f.IsResWalk a.dst v rest))

instance instDecidableIsResCycle [DecidableEq V] (f : M.Flow) :
    ∀ arcs : List (ResArc V), Decidable (f.IsResCycle arcs)
  | [] => inferInstanceAs (Decidable False)
  | a :: rest =>
    let _ := instDecidableIsResWalk f a.src a.src (a :: rest)
    inferInstanceAs (Decidable (f.IsResWalk a.src a.src (a :: rest) ∧
      ((a :: rest).map ResArc.src).Nodup))

/-- Minimum residual capacity along a list of residual arcs (`0` when empty). -/
def Flow.cycleBottleneck (f : M.Flow) : List (ResArc V) → ℕ
  | [] => 0
  | a :: as => as.foldl (fun acc b => min acc (f.resCap b)) (f.resCap a)

/-- Complementary slackness optimality condition for `f` and potentials `π : V → W`. -/
def CompSlackness [AddCommGroup W] [LE W] (M : CostNetwork V W) (f : M.Flow)
    (π : V → W) : Prop :=
  (∀ u v, f u v < M.cap u v → 0 ≤ M.cost u v + π u - π v) ∧
    (∀ u v, 0 < f u v → M.cost u v + π u - π v ≤ 0)

end Core

/-! ### Residual walks, bottleneck, and cycle cancellation -/

section CycleOps

variable {V : Type*} {W : Type*} [Fintype V] {M : CostNetwork V W}

theorem Flow.isResCycle_nodup {f : M.Flow} {arcs : List (ResArc V)} (h : f.IsResCycle arcs) :
    arcs.Nodup :=
  ((isSimpleCycle_arcGraph_iff (w := fun _ => ()) f).mpr h).nodup

theorem Flow.isResCycle_ne_nil {f : M.Flow} {arcs : List (ResArc V)} (h : f.IsResCycle arcs) :
    arcs ≠ [] :=
  ((isSimpleCycle_arcGraph_iff (w := fun _ => ()) f).mpr h).ne_nil

private theorem list_map_sub_isResWalk [DecidableEq V] {f : M.Flow} {u v : V} (x : V) :
    ∀ {arcs : List (ResArc V)}, f.IsResWalk u v arcs →
      (arcs.map fun a : ResArc V =>
        (if a.src = x then (1 : ℤ) else 0) - (if a.dst = x then 1 else 0)).sum =
        (if u = x then 1 else 0) - (if v = x then 1 else 0)
  | [], huv => by subst huv; simp
  | a :: rest, ⟨hsrc, _, hrest⟩ => by
    have ih := list_map_sub_isResWalk x hrest
    simp only [List.map_cons, List.sum_cons, hsrc] at ih ⊢
    omega

theorem Flow.pos_resCap_of_mem_isResCycle {f : M.Flow} {arcs : List (ResArc V)}
    (h : f.IsResCycle arcs) {a : ResArc V} (ha : a ∈ arcs) : 0 < f.resCap a :=
  ((isSimpleCycle_arcGraph_iff (w := fun _ => ()) f).mpr h).mem ha

private theorem Flow.foldl_resCap_le_acc (f : M.Flow) (arcs : List (ResArc V)) (n : ℕ) :
    arcs.foldl (fun acc b => min acc (f.resCap b)) n ≤ n := by
  induction arcs generalizing n with
  | nil => exact le_rfl
  | cons a rest ih =>
    exact (ih (min n (f.resCap a))).trans (min_le_left _ _)

private theorem Flow.foldl_resCap_le_mem (f : M.Flow) (arcs : List (ResArc V)) (n : ℕ)
    {a : ResArc V} (ha : a ∈ arcs) :
    arcs.foldl (fun acc b => min acc (f.resCap b)) n ≤ f.resCap a := by
  induction arcs generalizing n with
  | nil => simp at ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      exact (f.foldl_resCap_le_acc rest (min n (f.resCap a))).trans (min_le_right _ _)
    · exact ih (min n (f.resCap b)) h

private theorem Flow.foldl_resCap_pos (f : M.Flow) (arcs : List (ResArc V)) (n : ℕ)
    (hn : 0 < n) (hp : ∀ a ∈ arcs, 0 < f.resCap a) :
    0 < arcs.foldl (fun acc b => min acc (f.resCap b)) n := by
  induction arcs generalizing n with
  | nil => exact hn
  | cons a rest ih =>
    exact ih (min n (f.resCap a)) (lt_min hn (hp a (by simp)))
      (fun b hb => hp b (List.mem_cons_of_mem _ hb))

theorem Flow.cycleBottleneck_le {f : M.Flow} {arcs : List (ResArc V)} {a : ResArc V}
    (ha : a ∈ arcs) : f.cycleBottleneck arcs ≤ f.resCap a := by
  cases arcs with
  | nil => simp at ha
  | cons b rest =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      exact f.foldl_resCap_le_acc rest (f.resCap a)
    · exact f.foldl_resCap_le_mem rest (f.resCap b) h

theorem Flow.cycleBottleneck_pos {f : M.Flow} {arcs : List (ResArc V)}
    (hne : arcs ≠ []) (hpos : ∀ a ∈ arcs, 0 < f.resCap a) : 0 < f.cycleBottleneck arcs := by
  cases arcs with
  | nil => exact (hne rfl).elim
  | cons a rest =>
    exact f.foldl_resCap_pos rest (f.resCap a) (hpos a (by simp))
      (fun b hb => hpos b (List.mem_cons_of_mem _ hb))

private theorem sum_ite_mem_src [DecidableEq V] {arcs : List (ResArc V)} (hnodup : arcs.Nodup)
    (x : V) :
    (∑ w : V, ((if ⟨x, w, true⟩ ∈ arcs then (1 : ℤ) else 0) +
      (if ⟨x, w, false⟩ ∈ arcs then (1 : ℤ) else 0))) =
      (arcs.map fun a : ResArc V => if a.src = x then (1 : ℤ) else 0).sum := by
  have hpt : ∀ a : ResArc V, (if a.src = x then (1 : ℤ) else 0) =
      ∑ w : V, ((if a = ⟨x, w, true⟩ then 1 else 0) + (if a = ⟨x, w, false⟩ then 1 else 0)) := by
    rintro ⟨s, d, b⟩
    rcases eq_or_ne s x with rfl | hs <;> cases b <;> simp [*]
  simp only [← List.sum_toFinset _ hnodup, hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', List.mem_toFinset]

private theorem sum_ite_mem_dst [DecidableEq V] {arcs : List (ResArc V)} (hnodup : arcs.Nodup)
    (x : V) :
    (∑ w : V, ((if ⟨w, x, true⟩ ∈ arcs then (1 : ℤ) else 0) +
      (if ⟨w, x, false⟩ ∈ arcs then (1 : ℤ) else 0))) =
      (arcs.map fun a : ResArc V => if a.dst = x then (1 : ℤ) else 0).sum := by
  let flip : ResArc V → ResArc V := fun a => ⟨a.dst, a.src, a.isFwd⟩
  have hflip : Function.Injective flip := Function.Involutive.injective fun ⟨_, _, _⟩ => rfl
  simp only [← List.mem_map_of_injective hflip (a := ⟨_, x, _⟩)]
  rw [sum_ite_mem_src (hnodup.map hflip) x, List.map_map]
  rfl

/-- Raw arc-flow update adding `δ` on forward arcs of `arcs` and subtracting `δ` on backward arcs
of `arcs`. -/
def Flow.cancelCycleFun [DecidableEq V] (f : M.Flow) (arcs : List (ResArc V))
    (δ : ℕ) (u v : V) : ℕ :=
  (f u v + (if ⟨u, v, true⟩ ∈ arcs then δ else 0)) - (if ⟨v, u, false⟩ ∈ arcs then δ else 0)

private theorem Flow.cancelCycleFun_coe [DecidableEq V] (f : M.Flow) {arcs : List (ResArc V)}
    {δ : ℕ} (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) (u v : V) :
    (f.cancelCycleFun arcs δ u v : ℤ) =
      (f u v : ℤ) + (if ⟨u, v, true⟩ ∈ arcs then (δ : ℤ) else 0) -
        (if ⟨v, u, false⟩ ∈ arcs then (δ : ℤ) else 0) := by
  unfold Flow.cancelCycleFun
  by_cases h2 : (⟨v, u, false⟩ : ResArc V) ∈ arcs
  · have : δ ≤ f u v := hδ ⟨v, u, false⟩ h2
    split_ifs <;> omega
  · by_cases h1 : (⟨u, v, true⟩ : ResArc V) ∈ arcs <;> simp [h1, h2]

private theorem list_map_sum_sub {α : Type*} (f g : α → ℤ) :
    ∀ l : List α, (l.map f).sum - (l.map g).sum = (l.map fun a => f a - g a).sum
  | [] => by simp
  | a :: rs => by
    have ih := list_map_sum_sub f g rs
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem Flow.cancelCycle_le_cap [DecidableEq V] (f : M.Flow) {arcs : List (ResArc V)}
    {δ : ℕ} (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) (u v : V) :
    f.cancelCycleFun arcs δ u v ≤ M.cap u v := by
  unfold Flow.cancelCycleFun
  have hle := f.le_cap u v
  split_ifs
  · have hres : δ ≤ M.cap u v - f u v := hδ ⟨u, v, true⟩ ‹_›
    omega
  · have hres : δ ≤ M.cap u v - f u v := hδ ⟨u, v, true⟩ ‹_›
    omega
  · omega
  · exact hle

private theorem Flow.cancelCycle_balance_eq [DecidableEq V] (f : M.Flow) {arcs : List (ResArc V)}
    (hc : f.IsResCycle arcs) {δ : ℕ} (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) (x : V) :
    (∑ w : V, (f.cancelCycleFun arcs δ x w : ℤ)) -
        (∑ u : V, (f.cancelCycleFun arcs δ u x : ℤ)) = M.balance x := by
  have hnodup := Flow.isResCycle_nodup hc
  cases arcs with
  | nil => exact hc.elim
  | cons a₀ rest =>
    have hw : f.IsResWalk a₀.src a₀.src (a₀ :: rest) := hc.1
    have hnet :
        (∑ w : V, ((f.cancelCycleFun (a₀ :: rest) δ x w : ℤ) -
            (f.cancelCycleFun (a₀ :: rest) δ w x : ℤ))) = M.balance x := by
      have hpt : ∀ w : V,
          (f.cancelCycleFun (a₀ :: rest) δ x w : ℤ) -
              (f.cancelCycleFun (a₀ :: rest) δ w x : ℤ) =
            ((f x w : ℤ) - (f w x : ℤ)) +
              (δ : ℤ) * (((if ⟨x, w, true⟩ ∈ a₀ :: rest then (1 : ℤ) else 0) +
                (if ⟨x, w, false⟩ ∈ a₀ :: rest then 1 else 0)) -
                ((if ⟨w, x, true⟩ ∈ a₀ :: rest then (1 : ℤ) else 0) +
                  (if ⟨w, x, false⟩ ∈ a₀ :: rest then 1 else 0))) := by
        intro w
        rw [Flow.cancelCycleFun_coe f hδ x w, Flow.cancelCycleFun_coe f hδ w x]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib, sum_ite_mem_src hnodup x, sum_ite_mem_dst hnodup x]
      rw [list_map_sum_sub, list_map_sub_isResWalk x hw, sub_self, mul_zero, add_zero]
      exact f.balance_eq x
    rwa [Finset.sum_sub_distrib] at hnet

/-- Cancel `δ` units of flow around a residual cycle `arcs` (`δ ≤ f.resCap a` for all `a ∈ arcs`).
-/
def Flow.cancelCycle [DecidableEq V] (f : M.Flow) (arcs : List (ResArc V))
    (hc : f.IsResCycle arcs) (δ : ℕ) (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) : M.Flow where
  toFun := f.cancelCycleFun arcs δ
  le_cap u v := by exact f.cancelCycle_le_cap hδ u v
  balance_eq x := by exact f.cancelCycle_balance_eq hc hδ x

@[simp] theorem Flow.cancelCycle_apply [DecidableEq V] (f : M.Flow) {arcs : List (ResArc V)}
    (hc : f.IsResCycle arcs) {δ : ℕ} (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) (u v : V) :
    f.cancelCycle arcs hc δ hδ u v = f.cancelCycleFun arcs δ u v := rfl

private theorem sum_resCost_ite [DecidableEq V] [AddCommGroup W] (M : CostNetwork V W)
    (arcs : List (ResArc V)) (hnodup : arcs.Nodup) :
    (∑ u : V, ∑ v : V,
      ((if ⟨u, v, true⟩ ∈ arcs then (1 : ℕ) else 0) • M.cost u v -
        (if ⟨v, u, false⟩ ∈ arcs then (1 : ℕ) else 0) • M.cost u v)) =
      M.walkCost arcs := by
  have hpt : ∀ a : ResArc V, M.resCost a = ∑ u : V, ∑ v : V,
      ((if a = ⟨u, v, true⟩ then M.cost u v else 0) -
        (if a = ⟨v, u, false⟩ then M.cost u v else 0)) := by
    rintro ⟨s, d, b⟩
    cases b <;> simp [resCost, ite_and, Finset.sum_ite_irrel]
  simp only [walkCost, ← List.sum_toFinset _ hnodup, hpt]
  rw [Finset.sum_comm (s := arcs.toFinset)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s := arcs.toFinset)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', List.mem_toFinset, ite_smul, one_smul,
    zero_smul]

/-- Canceling `δ` units along a residual cycle `arcs` changes `totalCost` by `δ • M.walkCost arcs`.
-/
theorem Flow.totalCost_cancelCycle [DecidableEq V] [AddCommGroup W] (f : M.Flow)
    {arcs : List (ResArc V)} (hc : f.IsResCycle arcs) {δ : ℕ}
    (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) :
    (f.cancelCycle arcs hc δ hδ).totalCost - f.totalCost = δ • M.walkCost arcs := by
  have hnodup := Flow.isResCycle_nodup hc
  have hpt : ∀ u v : V,
      (f.cancelCycle arcs hc δ hδ u v) • M.cost u v - f u v • M.cost u v =
        δ • ((if ⟨u, v, true⟩ ∈ arcs then (1 : ℕ) else 0) • M.cost u v -
          (if ⟨v, u, false⟩ ∈ arcs then (1 : ℕ) else 0) • M.cost u v) := by
    intro u v
    simp only [Flow.cancelCycle_apply, ← natCast_zsmul, Flow.cancelCycleFun_coe f hδ]
    split_ifs <;> simp [add_smul, sub_smul]
  unfold Flow.totalCost
  simp only [← Finset.sum_sub_distrib, hpt, ← Finset.smul_sum]
  rw [sum_resCost_ite M arcs hnodup]

theorem Flow.totalCost_cancelCycle_lt [DecidableEq V] [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] (f : M.Flow) {arcs : List (ResArc V)} (hc : f.IsResCycle arcs)
    {δ : ℕ} (hδ_pos : 0 < δ) (hδ : ∀ a ∈ arcs, δ ≤ f.resCap a) (hneg : M.walkCost arcs < 0) :
    (f.cancelCycle arcs hc δ hδ).totalCost < f.totalCost :=
  sub_lt_zero.mp (f.totalCost_cancelCycle hc hδ ▸ Right.nsmul_neg hδ_pos hneg)

end CycleOps

/-! ### Complementary slackness optimality -/

section PotentialSufficiency

variable {V : Type*} {W : Type*} [Fintype V] {M : CostNetwork V W}

/-- The vertex balances of any network admitting a feasible flow sum to zero. -/
theorem sum_balance_eq_zero_of_flow (f : M.Flow) : (∑ v : V, M.balance v) = 0 := by
  simp only [← f.balance_eq, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- Flow conservation identity against vertex potentials:
`∑ u, ∑ v, f u v • (π u - π v) = ∑ u, M.balance u • π u`. -/
theorem sum_balance_smul_potential [AddCommGroup W] (f : M.Flow) (π : V → W) :
    (∑ u : V, ∑ v : V, f u v • (π u - π v)) = ∑ u : V, M.balance u • π u := by
  simp only [← natCast_zsmul, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun u v => (f u v : ℤ) • π v), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, f.balance_eq u]

/-- Flow conservation across a vertex set `S`: the flow out of `S` minus the flow into `S` is the
sum of the balances on `S`. -/
theorem Flow.sum_cut_sub_sum_cut [DecidableEq V] (f : M.Flow) (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, (f u v : ℤ)) - (∑ u ∈ S, ∑ v ∈ Sᶜ, (f v u : ℤ)) =
      ∑ u ∈ S, M.balance u := by
  simp only [← f.balance_eq, Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl S,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := S), add_sub_add_left_eq_sub]

/-- **Complementary slackness implies minimum cost** ([Klein1967], [Schrijver2003], Chapter 12,
locator not re-verified against primary PDF): any feasible flow admitting potentials `π` with
`CompSlackness M f π` minimizes `totalCost` among all feasible flows of `M`. -/
theorem isMinCost_of_compSlackness [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    {f : M.Flow} {π : V → W} (hcs : M.CompSlackness f π) : f.IsMinCost := by
  intro g
  have hsum : (∑ u : V, ∑ v : V, f u v • (M.cost u v + π u - π v)) ≤
      ∑ u : V, ∑ v : V, g u v • (M.cost u v + π u - π v) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      rcases Nat.lt_trichotomy (f u v) (g u v) with hlt | heq | hgt
      · exact nsmul_le_nsmul_left (hcs.1 u v (lt_of_lt_of_le hlt (g.le_cap u v))) hlt.le
      · rw [heq]
      · rw [← Nat.sub_add_cancel hgt.le, add_nsmul]
        exact add_le_of_nonpos_left (nsmul_nonpos (hcs.2 u v (by omega)) _)
  simpa only [Flow.totalCost, add_sub_assoc, nsmul_add, Finset.sum_add_distrib,
    sum_balance_smul_potential, add_le_add_iff_right] using hsum

end PotentialSufficiency

/-! ### Residual negative-cycle / potential finder via certifying Bellman–Ford -/

section BellmanFordBridge

variable {V : Type*} {W : Type*} [Fintype V]

private theorem compSlackness_iff_isFeasiblePotential [AddCommGroup W] [PartialOrder W]
    [IsOrderedAddMonoid W] {M : CostNetwork V W} (f : M.Flow) (π : V → W) :
    M.CompSlackness f π ↔ M.resGraph.IsFeasiblePotential (fun a => 0 < f.resCap a) π := by
  constructor
  · rintro ⟨hfwd, hrev⟩ ⟨u, v, b⟩ hpos
    cases b
    · simp only [Flow.resCap, Bool.false_eq_true, ↓reduceIte] at hpos
      simp only [resCost, Bool.false_eq_true, ↓reduceIte]
      have h := hrev v u hpos
      rw [← sub_eq_add_neg, le_sub_iff_add_le, add_comm]
      exact sub_nonpos.mp h
    · simp only [Flow.resCap, ↓reduceIte, Nat.sub_pos_iff_lt] at hpos
      simp only [resCost, ↓reduceIte]
      rw [add_comm]
      exact sub_nonneg.mp (hfwd u v hpos)
  · intro hpot
    refine ⟨fun u v hlt => ?_, fun u v hpos => ?_⟩
    · have h := hpot ⟨u, v, true⟩ (by simpa [Flow.resCap] using hlt)
      simp only [resCost, ↓reduceIte] at h
      exact sub_nonneg.mpr (add_comm (M.cost u v) (π u) ▸ h)
    · have h := hpot ⟨v, u, false⟩ (by simpa [Flow.resCap] using hpos)
      simp only [resCost, Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg] at h
      exact sub_nonpos.mpr (add_comm (M.cost u v) (π u) ▸ le_sub_iff_add_le.mp h)

/-- All positive-residual-capacity arcs of `f` whose endpoints lie in `vs`. -/
def allResArcs (M : CostNetwork V W) (vs : List V) (f : M.Flow) : List (ResArc V) :=
  vs.flatMap fun u => vs.flatMap fun v =>
    (if f u v < M.cap u v then [⟨u, v, true⟩] else []) ++
      (if 0 < f v u then [⟨u, v, false⟩] else [])

private theorem mem_allResArcs {M : CostNetwork V W} {vs : List V} {f : M.Flow}
    {a : ResArc V} :
    a ∈ allResArcs M vs f ↔ a.src ∈ vs ∧ a.dst ∈ vs ∧ 0 < f.resCap a := by
  rcases a with ⟨u, v, b⟩
  cases b <;> simp [allResArcs, Flow.resCap, tsub_pos_iff_lt]

/-- Run the shared certifying Bellman–Ford solver (`ArcGraph.findNegCycleOrPotential`) on `f`'s
residual network, returning either a negative simple residual cycle (`Sum.inl cyc`) or
complementary-slackness potentials (`Sum.inr π`). -/
def findNegCycleOrPotential [DecidableEq V] [AddCommGroup W] [LinearOrder W]
    (M : CostNetwork V W) (vs : List V) (f : M.Flow) : List (ResArc V) ⊕ (V → W) :=
  (ArcGraph.mk ResArc.src ResArc.dst M.resCost).findNegCycleOrPotential vs (allResArcs M vs f)

theorem findNegCycleOrPotential_spec [DecidableEq V] [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {M : CostNetwork V W} {vs : List V} (hvs : ∀ v, v ∈ vs) (f : M.Flow) :
    match findNegCycleOrPotential M vs f with
    | Sum.inl cyc => f.IsResCycle cyc ∧ M.walkCost cyc < 0
    | Sum.inr π => M.CompSlackness f π := by
  have harcs : ∀ a ∈ allResArcs M vs f, 0 < f.resCap a := fun a ha => (mem_allResArcs.mp ha).2.2
  have hall : ∀ a, 0 < f.resCap a → a ∈ allResArcs M vs f := fun a ha =>
    mem_allResArcs.mpr ⟨hvs a.src, hvs a.dst, ha⟩
  have hspec := ArcGraph.findNegCycleOrPotential_spec (G := M.resGraph) hvs harcs hall
  dsimp only [findNegCycleOrPotential]
  rcases hfind : M.resGraph.findNegCycleOrPotential vs (allResArcs M vs f) with cyc | π <;>
    rw [hfind] at hspec
  · exact ⟨(isSimpleCycle_arcGraph_iff (w := M.resCost) f).mp hspec.1, hspec.2⟩
  · exact (compSlackness_iff_isFeasiblePotential f π).mpr hspec

end BellmanFordBridge

/-! ### Klein's negative-cycle optimality theorem -/

section KleinOptimality

variable {V : Type*} {W : Type*} [Fintype V] {M : CostNetwork V W}

private theorem exists_compSlackness_of_not_exists_negCycle [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {f : M.Flow}
    (hno : ¬ ∃ arcs : List (ResArc V), f.IsResCycle arcs ∧ M.walkCost arcs < 0) :
    ∃ π : V → W, M.CompSlackness f π := by
  classical
  let vs : List V := (Finset.univ : Finset V).toList
  have hvs : ∀ v, v ∈ vs := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  have harcs : ∀ a ∈ allResArcs M vs f, 0 < f.resCap a := fun a ha => (mem_allResArcs.mp ha).2.2
  have hall : ∀ a, 0 < f.resCap a → a ∈ allResArcs M vs f := fun a ha =>
    mem_allResArcs.mpr ⟨hvs a.src, hvs a.dst, ha⟩
  obtain ⟨π, hπ⟩ :=
    (ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle (G := M.resGraph)
      hvs harcs hall).mpr fun ⟨cyc, hc, hneg⟩ =>
        hno ⟨cyc, (isSimpleCycle_arcGraph_iff (w := M.resCost) f).mp hc, hneg⟩
  exact ⟨π, (compSlackness_iff_isFeasiblePotential f π).mpr hπ⟩

/-- **Klein's negative-cycle optimality theorem** ([Klein1967], pp. 205–220, locator not
re-verified against primary PDF; [Schrijver2003], Chapter 12, locator not re-verified against
primary PDF): a feasible flow has minimum cost if and only if its residual network contains no
negative-cost simple cycle. -/
theorem isMinCost_iff_not_exists_negCycle [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (f : M.Flow) :
    f.IsMinCost ↔ ¬ ∃ arcs : List (ResArc V), f.IsResCycle arcs ∧ M.walkCost arcs < 0 := by
  refine ⟨fun hmin ⟨arcs, hc, hneg⟩ => ?_, fun hno =>
    (exists_compSlackness_of_not_exists_negCycle hno).elim fun _ => isMinCost_of_compSlackness⟩
  classical
  have hδ_pos : 0 < f.cycleBottleneck arcs :=
    Flow.cycleBottleneck_pos (Flow.isResCycle_ne_nil hc) fun _ =>
      Flow.pos_resCap_of_mem_isResCycle hc
  exact (Flow.totalCost_cancelCycle_lt f hc hδ_pos
    (fun _ => Flow.cycleBottleneck_le) hneg).not_ge (hmin _)

/-- **Complementary slackness optimality theorem** ([Schrijver2003], Chapter 12, locator not
re-verified against primary PDF): a feasible flow has minimum cost if and only if it admits
complementary-slackness node potentials. -/
theorem isMinCost_iff_exists_compSlackness [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    (f : M.Flow) :
    f.IsMinCost ↔ ∃ π : V → W, M.CompSlackness f π :=
  ⟨fun hmin =>
    exists_compSlackness_of_not_exists_negCycle
      ((isMinCost_iff_not_exists_negCycle f).mp hmin),
   fun ⟨_, hcs⟩ => isMinCost_of_compSlackness hcs⟩

end KleinOptimality

/-! ### Cycle canceling algorithm and existence of minimum-cost flows -/

section CycleCanceling

variable {V : Type*} {W : Type*} [Fintype V]

/-- Result of executable negative-cycle canceling on `M : CostNetwork V W`. -/
structure CycleCancelOutput (M : CostNetwork V W) where
  /-- Optimal feasible flow returned upon termination. -/
  flow : M.Flow
  /-- Complementary-slackness node potentials certifying optimality of `flow`. -/
  potential : V → W
  /-- Number of negative-cycle cancellations performed. -/
  cancellations : ℕ

/-- Iteratively find and cancel negative residual cycles up to `fuel` steps, returning an
optimal flow and complementary-slackness potentials once none remain. -/
def cycleCancelLoop [DecidableEq V] [AddCommGroup W] [LinearOrder W]
    (M : CostNetwork V W) (vs : List V) : ℕ → M.Flow → ℕ → CycleCancelOutput M
  | 0, f, count =>
    match findNegCycleOrPotential M vs f with
    | Sum.inl _ => ⟨f, fun _ => 0, count⟩
    | Sum.inr π => ⟨f, π, count⟩
  | fuel + 1, f, count =>
    match findNegCycleOrPotential M vs f with
    | Sum.inr π => ⟨f, π, count⟩
    | Sum.inl cyc =>
      if hc : f.IsResCycle cyc then
        let δ := f.cycleBottleneck cyc
        cycleCancelLoop M vs fuel (f.cancelCycle cyc hc δ fun _ ha => Flow.cycleBottleneck_le ha)
          (count + 1)
      else ⟨f, fun _ => 0, count⟩

private def flowToCapMap {M : CostNetwork V W} (f : M.Flow) :
    ∀ p : V × V, Fin (M.cap p.1 p.2 + 1) :=
  fun p => ⟨f p.1 p.2, Nat.lt_succ_of_le (f.le_cap p.1 p.2)⟩

private theorem flowToCapMap_injective {M : CostNetwork V W} :
    Function.Injective (flowToCapMap : M.Flow → ∀ p : V × V, Fin (M.cap p.1 p.2 + 1)) := by
  intro f g h
  ext u v
  exact congr_arg Fin.val (congr_fun h (u, v))

private noncomputable def cheaperCapMaps [DecidableEq V] [AddCommMonoid W] [LT W]
    (M : CostNetwork V W) (bound : W) : Finset (∀ p : V × V, Fin (M.cap p.1 p.2 + 1)) :=
  open scoped Classical in
  Finset.univ.filter fun m => ∃ g : M.Flow, flowToCapMap g = m ∧ g.totalCost < bound

private theorem mem_cheaperCapMaps [DecidableEq V] [AddCommMonoid W] [LT W]
    {M : CostNetwork V W} {bound : W} {m : ∀ p : V × V, Fin (M.cap p.1 p.2 + 1)} :
    m ∈ cheaperCapMaps M bound ↔ ∃ g : M.Flow, flowToCapMap g = m ∧ g.totalCost < bound := by
  classical
  simp [cheaperCapMaps]

private theorem cycleCancelLoop_spec [DecidableEq V] [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {M : CostNetwork V W} {vs : List V} (hvs : ∀ v, v ∈ vs)
    (rank : M.Flow → ℕ) (h0 : ∀ f, rank f = 0 → f.IsMinCost)
    (hdrop : ∀ f f' : M.Flow, f'.totalCost < f.totalCost → rank f' < rank f)
    (P : M.Flow → ℕ → M.Flow → ℕ → Prop) (hP_refl : ∀ f c, P f c f c)
    (hP_step : ∀ {f₁ c₁ f₂ c₂ f₃ c₃}, f₂.totalCost < f₁.totalCost → c₂ = c₁ + 1 →
      P f₂ c₂ f₃ c₃ → P f₁ c₁ f₃ c₃) :
    ∀ (fuel : ℕ) (f : M.Flow) (count : ℕ), rank f ≤ fuel →
      let out := cycleCancelLoop M vs fuel f count
      out.flow.IsMinCost ∧ M.CompSlackness out.flow out.potential ∧
        P f count out.flow out.cancellations
  | 0, f, count, hfuel => by
    have hmin : f.IsMinCost := h0 f (Nat.eq_zero_of_le_zero hfuel)
    have hspec := findNegCycleOrPotential_spec hvs f
    dsimp only [cycleCancelLoop]
    rcases hfind : findNegCycleOrPotential M vs f with cyc | π <;> rw [hfind] at hspec
    · exact absurd ⟨cyc, hspec⟩ ((isMinCost_iff_not_exists_negCycle f).mp hmin)
    · exact ⟨hmin, hspec, hP_refl f count⟩
  | fuel + 1, f, count, hfuel => by
    have hspec := findNegCycleOrPotential_spec hvs f
    dsimp only [cycleCancelLoop]
    rcases hfind : findNegCycleOrPotential M vs f with cyc | π <;> rw [hfind] at hspec
    · obtain ⟨hc, hneg⟩ := hspec
      dsimp only
      split_ifs
      set δ := f.cycleBottleneck cyc
      set f' := f.cancelCycle cyc hc δ fun _ ha => Flow.cycleBottleneck_le ha
      have hδ_pos : 0 < δ :=
        Flow.cycleBottleneck_pos (Flow.isResCycle_ne_nil hc)
          (fun _ ha => Flow.pos_resCap_of_mem_isResCycle hc ha)
      have hlt_cost : f'.totalCost < f.totalCost :=
        Flow.totalCost_cancelCycle_lt f hc hδ_pos (fun _ ha => Flow.cycleBottleneck_le ha) hneg
      have hrank_lt := hdrop f f' hlt_cost
      obtain ⟨hmin, hcs, hP⟩ :=
        cycleCancelLoop_spec hvs rank h0 hdrop P hP_refl hP_step fuel f' (count + 1) (by omega)
      exact ⟨hmin, hcs, hP_step hlt_cost rfl hP⟩
    · exact ⟨isMinCost_of_compSlackness hspec, hspec, hP_refl f count⟩

/-- Any feasible flow network with linearly ordered additive group costs admits a minimum-cost
feasible flow and complementary-slackness potentials. -/
theorem exists_isMinCost_of_feasible [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]
    {M : CostNetwork V W} (hfeas : Nonempty M.Flow) :
    ∃ (f : M.Flow) (π : V → W), f.IsMinCost ∧ M.CompSlackness f π := by
  classical
  obtain ⟨f₀⟩ := hfeas
  let vs : List V := (Finset.univ : Finset V).toList
  have hvs : ∀ v, v ∈ vs := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  let fuel := Fintype.card (∀ p : V × V, Fin (M.cap p.1 p.2 + 1))
  have h0 (f : M.Flow) (hcard0 : (cheaperCapMaps M f.totalCost).card = 0) : f.IsMinCost :=
    fun g => not_lt.mp fun hlt =>
      Finset.card_ne_zero_of_mem (mem_cheaperCapMaps.mpr ⟨g, rfl, hlt⟩) hcard0
  have hdrop (f f' : M.Flow) (hlt : f'.totalCost < f.totalCost) :
      (cheaperCapMaps M f'.totalCost).card < (cheaperCapMaps M f.totalCost).card := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun m hm => ?_).mpr ?_)
    · obtain ⟨g, hmap, hg⟩ := mem_cheaperCapMaps.mp hm
      exact mem_cheaperCapMaps.mpr ⟨g, hmap, hg.trans hlt⟩
    · refine ⟨flowToCapMap f', mem_cheaperCapMaps.mpr ⟨f', rfl, hlt⟩, fun hmem => ?_⟩
      obtain ⟨g, hmap, hg⟩ := mem_cheaperCapMaps.mp hmem
      exact lt_irrefl _ (flowToCapMap_injective hmap ▸ hg)
  have hcard : (cheaperCapMaps M f₀.totalCost).card ≤ fuel :=
    (Finset.card_le_univ _).trans_eq Finset.card_univ
  obtain ⟨hmin, hcs, _⟩ := cycleCancelLoop_spec hvs (fun f => (cheaperCapMaps M f.totalCost).card)
    h0 hdrop (fun _ _ _ _ => True) (fun _ _ => trivial) (fun _ _ h => h) fuel f₀ 0 hcard
  exact ⟨_, _, hmin, hcs⟩


end CycleCanceling
end CostNetwork
end Cslib.Algorithms.Lean.MaxFlow
