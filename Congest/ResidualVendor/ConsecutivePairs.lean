/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

import Mathlib.Tactic



-- upstream: candidate


/-!
# Consecutive pairs in lists

This module relates `List.consecutivePairs` to `List.IsChain` and describes its endpoints,
length, distinctness, and interaction with `flatMap`.
-/


namespace List

/-- Adjacent ordered pairs, backported from later Mathlib. -/
def consecutivePairs {α : Type*} (l : List α) : List (α × α) := l.zip l.tail

@[simp] theorem consecutivePairs_nil {α : Type*} :
    List.consecutivePairs ([] : List α) = [] := rfl

@[simp] theorem consecutivePairs_cons_cons {α : Type*} (a b : α) (l : List α) :
    List.consecutivePairs (a :: b :: l) = (a, b) :: List.consecutivePairs (b :: l) := rfl

@[simp] theorem consecutivePairs_singleton {α : Type*} (a : α) :
    List.consecutivePairs [a] = [] := rfl

/-- Mapping a function over a list maps both endpoints of every consecutive pair. -/
theorem consecutivePairs_map {α β : Type*} (f : α → β) (l : List α) :
    (l.map f).consecutivePairs = l.consecutivePairs.map fun e => (f e.1, f e.2) := by
  unfold List.consecutivePairs
  rw [← List.map_tail, List.zip_map_left, List.zip_map_right, List.map_map]
  rfl

theorem length_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.length = l.length - 1 := by
  simp only [consecutivePairs, length_zip, length_tail, Nat.min_eq_right (Nat.sub_le _ _)]

private theorem zip_dropLast_tail {α : Type*} (l : List α) :
    l.dropLast.zip l.tail = l.consecutivePairs := by
  symm
  calc
    l.consecutivePairs = l.consecutivePairs.take l.tail.length := by
      rw [take_of_length_le (by rw [length_consecutivePairs, length_tail])]
    _ = l.dropLast.zip l.tail := by
      rw [consecutivePairs, zip_eq_zipWith, take_zipWith, take_length, length_tail,
        ← dropLast_eq_take, ← zip_eq_zipWith]

/-- A list is an `r`-chain exactly when each consecutive pair satisfies `r`. -/
theorem isChain_iff_forall_mem_consecutivePairs {α : Type*} {r : α → α → Prop} {l : List α} :
    l.IsChain r ↔ ∀ e ∈ l.consecutivePairs, r e.1 e.2 := by
  rw [isChain_iff_forall₂, forall₂_iff_zip, zip_dropLast_tail]
  exact ⟨fun h ⟨_, _⟩ he => h.2 he,
    fun h => ⟨length_dropLast.trans length_tail.symm, fun he => h _ he⟩⟩

theorem fst_mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.1 ∈ l :=
  (of_mem_zip he).1

theorem snd_mem_of_mem_consecutivePairs {α : Type*} {l : List α} {e : α × α}
    (he : e ∈ l.consecutivePairs) : e.2 ∈ l :=
  mem_of_mem_tail (of_mem_zip he).2

theorem map_fst_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.map Prod.fst = l.dropLast := by
  rw [← zip_dropLast_tail, map_fst_zip (by rw [length_dropLast, length_tail])]

theorem map_snd_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.map Prod.snd = l.tail :=
  map_snd_zip (length_tail.trans_le (Nat.sub_le _ _))

theorem length_consecutivePairs_add_one {α : Type*} {l : List α} (hl : l ≠ []) :
    l.consecutivePairs.length + 1 = l.length := by
  rw [length_consecutivePairs, Nat.sub_add_cancel (length_pos_iff_ne_nil.mpr hl)]

theorem consecutivePairs_ne_nil_of_head?_ne_getLast? {α : Type*} {l : List α} {a b : α}
    (hab : a ≠ b) (ha : l.head? = some a) (hb : l.getLast? = some b) :
    l.consecutivePairs ≠ [] := by
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at ha
  · simp only [head?_cons, Option.some.injEq] at ha
    simp only [getLast?_singleton, Option.some.injEq] at hb
    exact absurd (ha.symm.trans hb) hab
  · simp

theorem ne_of_mem_consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (he : (a, b) ∈ l.consecutivePairs) : a ≠ b :=
  isChain_iff_forall_mem_consecutivePairs.mp (Pairwise.isChain hl) (a, b) he

theorem Nodup.consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) :
    l.consecutivePairs.Nodup :=
  Nodup.of_map Prod.fst (map_fst_consecutivePairs l ▸ hl.sublist (dropLast_sublist l))

theorem not_swap_mem_consecutivePairs {α : Type*} {l : List α} (hl : l.Nodup) {a b : α}
    (he : (a, b) ∈ l.consecutivePairs) : (b, a) ∉ l.consecutivePairs := by
  induction l using twoStepInduction with
  | nil => simp at he
  | singleton => simp at he
  | cons_cons x y rest _ ih =>
    obtain ⟨hx, hnodup⟩ := nodup_cons.mp hl
    simp only [consecutivePairs_cons_cons, mem_cons, Prod.mk.injEq] at he ⊢
    intro hswap
    rcases he with ⟨rfl, rfl⟩ | he'
    · rcases hswap with ⟨hyx, _⟩ | hswap'
      · exact hx (hyx ▸ mem_cons_self)
      · exact hx (snd_mem_of_mem_consecutivePairs hswap')
    · rcases hswap with ⟨rfl, rfl⟩ | hswap'
      · exact hx (snd_mem_of_mem_consecutivePairs he')
      · exact ih y hnodup he' hswap'

/-- A list starting inside `S` and ending outside it has a consecutive pair leaving `S`. -/
theorem exists_mem_consecutivePairs_boundary {α : Type*} (S : α → Prop) :
    ∀ {l : List α} {a b : α}, l.head? = some a → l.getLast? = some b → S a → ¬ S b →
      ∃ e ∈ l.consecutivePairs, S e.1 ∧ ¬ S e.2
  | [], _, _, ha, _, _, _ => by simp at ha
  | [x], a, b, ha, hb, hSa, hSb => by
    simp only [head?_cons, Option.some.injEq] at ha
    simp only [getLast?_singleton, Option.some.injEq] at hb
    subst ha hb
    exact absurd hSa hSb
  | x :: y :: rest, a, b, ha, hb, hSa, hSb => by
    simp only [head?_cons, Option.some.injEq] at ha
    subst ha
    by_cases hy : S y
    · obtain ⟨e, he, hSe⟩ :=
        exists_mem_consecutivePairs_boundary S (l := y :: rest) rfl (by simpa using hb) hy hSb
      exact ⟨e, mem_cons_of_mem _ he, hSe⟩
    · exact ⟨(x, y), mem_cons_self, hSa, hy⟩

/-- Every list member distinct from the head is the second entry of a consecutive pair. -/
theorem exists_mem_consecutivePairs_snd_eq {α : Type*} {l : List α} {b : α}
    (hb : b ∈ l) (hh : l.head? ≠ some b) : ∃ a, (a, b) ∈ l.consecutivePairs := by
  have htail : b ∈ l.tail := by
    cases l with
    | nil => simp at hb
    | cons x xs => exact (mem_cons.mp hb).resolve_left fun h => hh (congrArg some h.symm)
  rw [← map_snd_consecutivePairs] at htail
  obtain ⟨⟨a, _⟩, he, rfl⟩ := mem_map.mp htail
  exact ⟨a, he⟩

theorem consecutivePairs_append {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    List.consecutivePairs (l₁ ++ l₂) =
      List.consecutivePairs l₁ ++ (l₁.getLast h₁, l₂.head h₂) :: List.consecutivePairs l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a xs ih =>
    rcases xs with _ | ⟨b, ys⟩
    · rcases l₂ with _ | ⟨c, zs⟩
      · exact absurd rfl h₂
      · rfl
    · simp only [List.cons_append, consecutivePairs_cons_cons,
        List.getLast_cons (List.cons_ne_nil b ys)]
      exact congrArg ((a, b) :: ·) (ih (List.cons_ne_nil b ys))

theorem consecutivePairs_append_singleton {α : Type*} {l : List α} {a b : α} (hl : l ≠ [])
    (ha : l.getLast? = some a) : (l ++ [b]).consecutivePairs = l.consecutivePairs ++ [(a, b)] := by
  rw [getLast?_eq_some_getLast hl, Option.some.injEq] at ha
  simp only [consecutivePairs_append hl (cons_ne_nil _ _), head_cons, consecutivePairs_singleton,
    ha]


end List
