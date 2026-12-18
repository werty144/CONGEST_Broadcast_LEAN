/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Mathlib.Tactic
import Congest.ResidualVendor.ConsecutivePairs


-- upstream: candidate


/-!
# Integral Network Flows and the Max-Flow / Min-Cut Theorem

Formalizes finite directed flow networks with non-negative integral arc capacities, feasible
integral flows, `s`-`t` cuts, residual networks, simple augmenting paths, and the **Ford–Fulkerson
Max-Flow / Min-Cut Theorem** ([FordFulkerson1956], Theorem 1, pp. 400–402; [FordFulkerson1962],
Chapter I, Sections 4–8; [CLRS2009], Sections 26.1–26.2, Theorem 26.6).

## Model and source mapping

* **Flow network (`Network V`):** directed capacities `cap : V → V → ℕ` (`0` for absent arcs) with
  designated source `s : V` and sink `t : V`. Unlike [CLRS2009], Section 26.1, which forbids
  antiparallel arcs, `Network V` permits arbitrary antiparallel capacities `cap u v` and `cap v u`
  (as in [EdmondsKarp1972], Section 1.1, p. 249) as well as arcs entering `s` or leaving `t`.
* **Feasible flow (`Network.Flow`):** non-negative integral arc flow `f : V → V → ℕ` bounded by
  `cap` (`f u v ≤ cap u v`) and satisfying inflow-equals-outflow conservation
  `∑ u, f u v = ∑ w, f v w` at every intermediate vertex `v ≠ s, t`. Its net `value : ℤ` is the net
  outflow from `s` (`(∑ w, (f s w : ℤ)) - (∑ u, (f u s : ℤ))`).
* **Residual capacity (`Flow.resCap`):** `resCap f u v = (cap u v - f u v) + f v u`, combining
  unused forward capacity on `(u, v)` with cancellable reverse flow on `(v, u)`.
* **Source comparison:** [FordFulkerson1956], pp. 399–402 states Theorem 1 (*Minimal cut theorem*)
  in the chain-flow / disconnecting-arc-set model; here we formalize the equivalent arc-flow,
  residual-network, and vertex-partition `s`-`t` cut formulation of [FordFulkerson1962], Chapter I,
  Sections 4–8 and [CLRS2009], Theorem 26.6, specialized to non-negative integral capacities `ℕ`.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.Network`: integral directed flow network on vertex type `V`
  (with equivalence transport `Network.reindex`).
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow`: feasible integral flow on `N`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.IsCut`, `Network.cutCapacity`, `Network.IsMinCut`:
  vertex-partition `s`-`t` cuts and their forward capacities.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.resCap`: residual arc capacity.
* `List.consecutivePairs`, `Flow.IsAugmentingPath`, `Flow.bottleneck`,
  `Flow.augment`: simple residual `s`-`t` augmenting paths and bottleneck flow augmentation.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.reachableCut`: residual-reachability `s`-`t` cut.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_eq_netFlow_across_cut`: net flow across any
  `s`-`t` cut equals `f.value`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_le_cutCapacity`: weak duality
  (`f.value ≤ cutCapacity S` for every feasible flow `f` and `s`-`t` cut `S`).
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_eq_cutCapacity_of_resCap_eq_zero`: a flow with
  no residual capacity leaving a cut has the cut's capacity as value.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.isMaxFlow_iff_not_exists_augmentingPath` and
  `isMaxFlow_iff_exists_cut_value_eq`: Ford–Fulkerson optimality characterizations.
* `Cslib.Algorithms.Lean.MaxFlow.Network.exists_maxFlow_eq_minCut`: existence of an integral
  maximum flow and minimum `s`-`t` cut of equal value when `N.s ≠ N.t`.
* `Cslib.Algorithms.Lean.MaxFlow.Network.Flow.value_eq_zero_of_s_eq_t`: every flow has value `0`
  when `N.s = N.t`.
* `exists_list_of_reflTransGen`, `exists_nodup_list_of_reflTransGen`, and
  `reflTransGen_of_pathArcs`: the bridge between consecutive pairs and relation closure, via
  `List.isChain_iff_forall_mem_consecutivePairs`.
* `List.exists_mem_consecutivePairs_boundary`, `List.exists_mem_consecutivePairs_snd_eq`:
  a vertex list leaving a set has a boundary arc, and every non-head vertex is entered by an arc.

## References

* [L. R. Ford, Jr. and D. R. Fulkerson, *Maximal Flow Through a Network*][FordFulkerson1956]
* [L. R. Ford, Jr. and D. R. Fulkerson, *Flows in Networks*][FordFulkerson1962]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/


namespace Cslib.Algorithms.Lean.MaxFlow

/-- A directed flow network on vertex type `V` with non-negative integral arc capacities `cap`,
source `s`, and sink `t`. -/
structure Network (V : Type*) where
  /-- Non-negative integral capacity of each directed arc `(u, v)`. -/
  cap : V → V → ℕ
  /-- Source vertex. -/
  s : V
  /-- Sink vertex. -/
  t : V

/-- Tail suffix of `ys` starting at the first occurrence of `x` (`[]` when `x ∉ ys`). -/
private def suffixFrom {V : Type*} [DecidableEq V] (x : V) : List V → List V
  | [] => []
  | y :: ys => if y = x then y :: ys else suffixFrom x ys

/-- Constructive loop erasure turning any walk into a duplicate-free (`Nodup`) simple path with the
same endpoints and a subset of directed arcs. -/
def loopErase {V : Type*} [DecidableEq V] : List V → List V
  | [] => []
  | x :: xs =>
    let ys := loopErase xs
    if x ∈ ys then suffixFrom x ys else x :: ys

section PathLemmas

variable {V : Type*}

/-- A reflexive–transitive chain of `r`-steps from `u` to `v` is realized by a vertex list from `u`
to `v` whose consecutive pairs are `r`-steps (`List.exists_isChain_ne_nil_of_relationReflTransGen`
in `List.consecutivePairs` form). -/
theorem exists_list_of_reflTransGen {r : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen r u v) :
    ∃ p : List V, p.head? = some u ∧ p.getLast? = some v ∧ ∀ e ∈ p.consecutivePairs, r e.1 e.2 := by
  obtain ⟨p, hne, hc, hu, hv⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
  exact ⟨p, by rw [List.head?_eq_some_head hne, hu], by rw [List.getLast?_eq_some_getLast hne, hv],
    List.isChain_iff_forall_mem_consecutivePairs.mp hc⟩

/-- A vertex list from `u` to `v` whose consecutive pairs are `r`-steps gives a
reflexive–transitive chain of `r`-steps (`List.relationReflTransGen_of_exists_isChain` in
`List.consecutivePairs` form). -/
theorem reflTransGen_of_pathArcs {r : V → V → Prop} {p : List V} {u v : V}
    (hu : p.head? = some u) (hv : p.getLast? = some v) (hp : ∀ e ∈ p.consecutivePairs, r e.1 e.2) :
    Relation.ReflTransGen r u v := by
  have hne : p ≠ [] := by grind
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hu
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hv
  subst hu hv
  exact List.relationReflTransGen_of_exists_isChain p
    (List.isChain_iff_forall_mem_consecutivePairs.mpr hp) hne

private theorem pathArcs_suffix {l₁ l₂ : List V} (h : l₁ <:+ l₂) :
    l₁.consecutivePairs <:+ l₂.consecutivePairs := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact List.suffix_refl _
  | cons a pre' ih =>
    refine ih.trans ?_
    simp only [List.cons_append]
    rcases htail : pre' ++ l₁ with _ | ⟨b, rest⟩
    · exact List.suffix_refl []
    · exact List.suffix_cons (a, b) (List.consecutivePairs (b :: rest))

private theorem suffixFrom_eq_cons_and_suffix [DecidableEq V] {ys : List V} {x : V} (hx : x ∈ ys) :
    ∃ rest, suffixFrom x ys = x :: rest ∧ (x :: rest) <:+ ys := by
  induction ys with
  | nil => simp at hx
  | cons y ys' ih =>
    simp only [suffixFrom]
    by_cases hxy : y = x
    · subst hxy
      exact ⟨ys', by simp, List.suffix_refl _⟩
    · have hx' : x ∈ ys' := by grind
      obtain ⟨rest, hdrop, hsuf⟩ := ih hx'
      exact ⟨rest, by simp [hxy, hdrop], hsuf.trans (List.suffix_cons y ys')⟩

theorem head?_loopErase [DecidableEq V] (p : List V) : (loopErase p).head? = p.head? := by
  fun_induction loopErase p with
  | case1 | case3 => rfl
  | case2 x xs ys hx =>
    obtain ⟨rest, hdrop, _⟩ := suffixFrom_eq_cons_and_suffix hx
    rw [hdrop]
    rfl

private theorem getLast?_cons_of_ne_nil {α : Type*} {l : List α} {a : α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons b rest => rfl

theorem getLast?_loopErase [DecidableEq V] (p : List V) :
    (loopErase p).getLast? = p.getLast? := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs'⟩
    · rfl
    · have hys_ne : loopErase (y :: xs') ≠ [] := by
        intro hnil
        have hhead := head?_loopErase (y :: xs')
        rw [hnil] at hhead
        simp at hhead
      rw [loopErase]
      split_ifs with hx
      · obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
        obtain ⟨pre, hpre⟩ := hsuf
        rw [hdrop]
        have hlast : (pre ++ x :: rest).getLast? = (x :: rest).getLast? :=
          List.getLast?_append_of_ne_nil pre (List.cons_ne_nil x rest)
        rw [← hlast, hpre, ih, List.getLast?_cons_cons]
      · rw [getLast?_cons_of_ne_nil hys_ne, ih, List.getLast?_cons_cons]

theorem nodup_loopErase [DecidableEq V] (p : List V) : (loopErase p).Nodup := by
  fun_induction loopErase p with
  | case1 => exact List.nodup_nil
  | case2 x xs ys hx ih =>
    obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
    rw [hdrop]
    exact ih.sublist hsuf.sublist
  | case3 x xs ys hx ih => exact List.nodup_cons.mpr ⟨hx, ih⟩

theorem mem_pathArcs_loopErase [DecidableEq V] {p : List V} {e : V × V}
    (he : e ∈ List.consecutivePairs (loopErase p)) : e ∈ p.consecutivePairs := by
  induction p with
  | nil => simp [loopErase] at he
  | cons x xs ih =>
    rw [loopErase] at he
    split_ifs at he with hx
    · obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
      rw [hdrop] at he
      have he_ys : e ∈ List.consecutivePairs (loopErase xs) := (pathArcs_suffix hsuf).subset he
      have he_xs : e ∈ xs.consecutivePairs := ih he_ys
      rcases xs with _ | ⟨y, xs'⟩
      · simp at he_xs
      · exact List.mem_cons_of_mem (x, y) he_xs
    · rcases xs with _ | ⟨y, xs'⟩
      · simp [loopErase] at he
      · have hhead := head?_loopErase (y :: xs')
        rcases hys : loopErase (y :: xs') with _ | ⟨z, zs⟩
        · rw [hys] at hhead
          simp at hhead
        · rw [hys] at hhead he
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [List.consecutivePairs_cons_cons, List.mem_cons] at he ⊢
          rcases he with rfl | he'
          · exact .inl rfl
          · exact .inr (ih (hys ▸ he'))

theorem length_loopErase_le [DecidableEq V] (p : List V) : (loopErase p).length ≤ p.length := by
  fun_induction loopErase p with
  | case1 => rfl
  | case2 x xs ys hx ih =>
    obtain ⟨rest, hdrop, hsuf⟩ := suffixFrom_eq_cons_and_suffix hx
    rw [hdrop]
    exact le_trans hsuf.sublist.length_le (Nat.le_succ_of_le ih)
  | case3 x xs ys hx ih => exact Nat.succ_le_succ ih

/-- A reflexive–transitive chain of `r`-steps from `u` to `v` is realized by a duplicate-free
vertex list from `u` to `v` whose consecutive pairs are `r`-steps (loop erasure). -/
theorem exists_nodup_list_of_reflTransGen {r : V → V → Prop} {u v : V}
    (h : Relation.ReflTransGen r u v) :
    ∃ p : List V, p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ e ∈ p.consecutivePairs, r e.1 e.2 := by
  classical
  obtain ⟨p, hs, ht, harcs⟩ := exists_list_of_reflTransGen h
  exact ⟨loopErase p, nodup_loopErase p, by rw [head?_loopErase, hs],
    by rw [getLast?_loopErase, ht], fun e he => harcs e (mem_pathArcs_loopErase he)⟩

private theorem sum_ite_mem_fst [Fintype V] [DecidableEq V] {q : List (V × V)} (hq : q.Nodup)
    (u : V) :
    (∑ v : V, if (u, v) ∈ q then (1 : ℤ) else 0) =
      (q.map fun e => if e.1 = u then (1 : ℤ) else 0).sum := by
  rw [← List.sum_toFinset _ hq, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ => (u, v)) (fun _ hv => by simpa using hv)
    (fun _ _ _ _ h => congrArg Prod.snd h) ?_ (fun _ _ => rfl)
  rintro ⟨a, b⟩ h
  simp only [Finset.mem_filter, List.mem_toFinset] at h
  obtain ⟨hm, rfl⟩ := h
  exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- The in-arc count of `u` in `q`, obtained from `sum_ite_mem_fst` on the reversed arcs. -/
private theorem sum_ite_mem_snd [Fintype V] [DecidableEq V] {q : List (V × V)} (hq : q.Nodup)
    (u : V) :
    (∑ v : V, if (v, u) ∈ q then (1 : ℤ) else 0) =
      (q.map fun e => if e.2 = u then (1 : ℤ) else 0).sum := by
  have hmem : ∀ v, (v, u) ∈ q ↔ (u, v) ∈ q.map Prod.swap := fun v =>
    (List.mem_map_of_injective (a := (v, u)) Prod.swap_injective).symm
  simp only [hmem, sum_ite_mem_fst (hq.map Prod.swap_injective) u, List.map_map]
  rfl

private theorem map_pathArcs_sub_sum [DecidableEq V] {p : List V} {s t : V}
    (hs : p.head? = some s) (ht : p.getLast? = some t) (u : V) :
    ((p.consecutivePairs).map fun e =>
      (if e.1 = u then (1 : ℤ) else 0) - (if e.2 = u then 1 else 0)).sum =
      (if s = u then 1 else 0) - (if t = u then 1 else 0) := by
  induction p generalizing s with
  | nil => simp at hs
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    rcases rest with _ | ⟨y, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      simp
    · simp only [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons]
      have hrec := ih (s := y) rfl (by simpa using ht)
      omega

theorem sum_pathArcs_sign [Fintype V] [DecidableEq V] {p : List V} {s t : V}
    (hp : p.Nodup) (hs : p.head? = some s) (ht : p.getLast? = some t) (u : V) :
    (∑ v : V, ((if (u, v) ∈ p.consecutivePairs then (1 : ℤ) else 0) -
      (if (v, u) ∈ p.consecutivePairs then (1 : ℤ) else 0))) =
      (if s = u then 1 else 0) - (if t = u then 1 else 0) := by
  have hnodup := List.Nodup.consecutivePairs hp
  rw [Finset.sum_sub_distrib, sum_ite_mem_fst hnodup u, sum_ite_mem_snd hnodup u,
    ← map_pathArcs_sub_sum hs ht u]
  induction p.consecutivePairs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

end PathLemmas

namespace Network

variable {V : Type*}

section CutsAndFlows

variable [Fintype V] (N : Network V)

/-- A vertex set `S` is an `s`-`t` cut when it contains the source `N.s` and excludes the sink
`N.t`. -/
def IsCut (S : Finset V) : Prop := N.s ∈ S ∧ N.t ∉ S

instance instDecidableIsCut [DecidableEq V] (S : Finset V) :
    Decidable (N.IsCut S) := by
  unfold IsCut
  infer_instance

/-- Forward capacity of an `s`-`t` cut `S`: total capacity of arcs from `S` to `Finset.univ \ S`.
-/
def cutCapacity [DecidableEq V] (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, N.cap u v

/-- `S` is a minimum `s`-`t` cut if it is an `s`-`t` cut of minimum `cutCapacity`. -/
def IsMinCut [DecidableEq V] (S : Finset V) : Prop :=
  N.IsCut S ∧ ∀ T, N.IsCut T → N.cutCapacity S ≤ N.cutCapacity T

/-- A feasible integral flow on `N`: non-negative arc flows bounded by `N.cap` and conserved at
every vertex `v ≠ N.s, N.t`. -/
@[ext]
structure Flow where
  /-- Integral flow assigned to each directed arc `(u, v)`. -/
  toFun : V → V → ℕ
  /-- Capacity bound on every directed arc. -/
  le_cap : ∀ u v, toFun u v ≤ N.cap u v
  /-- Flow conservation (inflow equals outflow) at every intermediate vertex. -/
  conserve : ∀ v, v ≠ N.s → v ≠ N.t → ∑ u, toFun u v = ∑ w, toFun v w

instance : CoeFun N.Flow (fun _ => V → V → ℕ) := ⟨Flow.toFun⟩

namespace Flow

variable {N}

/-- The identically zero feasible flow on `N`. -/
def zero (N : Network V) : N.Flow where
  toFun _ _ := 0
  le_cap _ _ := Nat.zero_le _
  conserve _ _ _ := rfl

@[simp]
theorem zero_apply (u v : V) : Flow.zero N u v = 0 := rfl

/-- Net outflow from vertex `v`: total outgoing flow minus total incoming flow. -/
def netOut (f : N.Flow) (v : V) : ℤ :=
  (∑ w, (f v w : ℤ)) - (∑ u, (f u v : ℤ))

/-- Value of a flow `f`: net outflow from the source `N.s`. -/
def value (f : N.Flow) : ℤ := f.netOut N.s

@[simp]
theorem value_zero : (Flow.zero N).value = 0 := by
  simp [value, netOut]

theorem netOut_eq_zero (f : N.Flow) {v : V} (hvs : v ≠ N.s) (hvt : v ≠ N.t) :
    f.netOut v = 0 := by
  unfold netOut
  have h := congrArg (Nat.cast (R := ℤ)) (f.conserve v hvs hvt)
  rw [Nat.cast_sum, Nat.cast_sum] at h
  omega

theorem netOut_eq_sum_sub (f : N.Flow) (u : V) :
    f.netOut u = ∑ v, ((f u v : ℤ) - (f v u : ℤ)) := by
  rw [netOut, Finset.sum_sub_distrib]

/-- If source and sink coincide, every flow has value `0`: conservation holds at every other
vertex and net outflows sum to `0`. -/
theorem value_eq_zero_of_s_eq_t (f : N.Flow) (hst : N.s = N.t) : f.value = 0 := by
  have htot : ∑ v, f.netOut v = 0 := by
    simp only [netOut, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact sub_self _
  rw [Finset.sum_eq_single N.s (fun v _ hvs => f.netOut_eq_zero hvs (hst ▸ hvs))
    (fun h => absurd (Finset.mem_univ _) h)] at htot
  exact htot

/-- A feasible flow `f` is a maximum flow if every feasible flow on `N` has value at most
`f.value`. -/
def IsMaxFlow (f : N.Flow) : Prop :=
  ∀ g : N.Flow, g.value ≤ f.value

theorem value_nonneg_of_isMaxFlow {f : N.Flow} (hf : f.IsMaxFlow) : 0 ≤ f.value := by
  simpa using hf (Flow.zero N)

private theorem sum_univ_eq_add_sdiff [DecidableEq V] (S : Finset V) (g : V → ℤ) :
    ∑ v, g v = (∑ v ∈ S, g v) + ∑ v ∈ Finset.univ \ S, g v := by
  rw [← Finset.sum_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ S)]

/-- **Net-flow-across-cut lemma** ([FordFulkerson1962], Chapter I, Section 4, Lemma 4.1; [CLRS2009],
Lemma 26.4, p. 721): for every feasible flow `f` and `s`-`t` cut `S`, `f.value` equals the total
flow leaving `S` minus the total flow entering `S`. -/
theorem value_eq_netFlow_across_cut [DecidableEq V] (f : N.Flow) {S : Finset V} (hS : N.IsCut S) :
    f.value =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f u v : ℤ)) -
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f v u : ℤ)) := by
  have hval : f.value = ∑ u ∈ S, f.netOut u := by
    symm
    exact Finset.sum_eq_single N.s (fun u hu hus => f.netOut_eq_zero hus (fun h => hS.2 (h ▸ hu)))
      (fun hs => absurd hS.1 hs)
  simp only [hval, netOut, Finset.sum_sub_distrib, sum_univ_eq_add_sdiff S, Finset.sum_add_distrib]
  have hcomm : (∑ u ∈ S, ∑ v ∈ S, (f v u : ℤ)) = ∑ u ∈ S, ∑ v ∈ S, (f u v : ℤ) :=
    Finset.sum_comm
  omega


end Flow
end CutsAndFlows
end Network
end Cslib.Algorithms.Lean.MaxFlow
