import Congest.WalkExecution

/-!
# Extending token executions by inactive identifiers

An injective token renaming need not preserve the queue order. In an
unlimited execution all queued tokens are sent, so only membership matters.
Unused identifiers have no initial location and never issue a request.
-/

namespace Congest.TokenExtension

open WalkExecution Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {I J V : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable [Fintype V] [DecidableEq V]

/-- The extension is total even when the smaller token set is empty. -/
def extendStart (embed : I → J) (start : I → Option V) : J → Option V :=
  Function.extend embed start (fun _ => none)

def extendTape (embed : I → J) (request : Tape I V) : Tape J V :=
  fun t => Function.extend embed (request t) (fun _ => none)

@[simp] theorem start_embed (embed : I → J) (hinj : Function.Injective embed)
    (start : I → Option V) (i : I) : extendStart embed start (embed i) = start i :=
  hinj.extend_apply start (fun _ => none) i

@[simp] theorem tape_embed (embed : I → J) (hinj : Function.Injective embed)
    (request : Tape I V) (t : ℕ) (i : I) : extendTape embed request t (embed i) = request t i :=
  hinj.extend_apply (request t) (fun _ => none) i

theorem start_outside (embed : I → J) (start : I → Option V) (j : J)
    (hj : ¬ ∃ i, embed i = j) : extendStart embed start j = none :=
  Function.extend_apply' start (fun _ => none) j hj

theorem tape_outside (embed : I → J) (request : Tape I V) (t : ℕ) (j : J)
    (hj : ¬ ∃ i, embed i = j) : extendTape embed request t j = none :=
  Function.extend_apply' (request t) (fun _ => none) j hj

theorem extendStart_eq (embed : I → J) (hinj : Function.Injective embed)
    (small : I → Option V) (large : J → Option V)
    (hon : ∀ i, large (embed i) = small i)
    (hoff : ∀ j, (¬ ∃ i, embed i = j) → large j = none) :
    extendStart embed small = large := by
  funext j
  by_cases hj : ∃ i, embed i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [start_embed embed hinj, hon]
  · rw [start_outside embed small j hj, hoff j hj]

theorem extendTape_eq (embed : I → J) (hinj : Function.Injective embed)
    (small : Tape I V) (large : Tape J V)
    (hon : ∀ t i, large t (embed i) = small t i)
    (hoff : ∀ t j, (¬ ∃ i, embed i = j) → large t j = none) :
    extendTape embed small = large := by
  funext t
  exact extendStart_eq embed hinj (small t) (large t) (hon t) (hoff t)

theorem unlimited_seen_congr (B : ℕ) (left : Tape I V) (right : Tape J V)
    (startLeft : I → Option V) (startRight : J → Option V) (i : I) (j : J)
    (hstart : startLeft i = startRight j) (hrequest : ∀ t, left t i = right t j)
    (T : ℕ) (v : V) :
    i ∈ (unlimited B left startLeft T).seen v ↔ j ∈ (unlimited B right startRight T).seen v := by
  simp only [unlimited_seen, hstart, hrequest]

theorem unlimited_location_congr (B : ℕ) (left : Tape I V) (right : Tape J V)
    (startLeft : I → Option V) (startRight : J → Option V) (i : I) (j : J)
    (hstart : startLeft i = startRight j) (hrequest : ∀ t, left t i = right t j) (T : ℕ) :
    (unlimited B left startLeft T).location i = (unlimited B right startRight T).location j := by
  rw [unlimited_location, unlimited_location]
  induction T with
  | zero => exact hstart
  | succ T ih => simp only [idealPosition, hrequest, ih]

theorem previous_succ (B : ℕ) (request : Tape I V) (start : I → Option V)
    (t : ℕ) (v : V) (i : I) :
    (unlimited B request start (t+1)).previous v i =
      if i ∈ (unlimited B request start t).seen v then (unlimited B request start t).previous v i else
        match request t i with
        | none => (unlimited B request start t).previous v i
        | some (u,w) => if w = v then some u else (unlimited B request start t).previous v i := by
  change (update B request t (unlimited B request start t)
    (queues request t (unlimited B request start t))).previous v i = _
  cases h : request t i with
  | none => simp [update, h]
  | some e => cases e with
    | mk u w => simp [update, h, unlimited_present]

theorem firstTime_succ (B : ℕ) (request : Tape I V) (start : I → Option V)
    (t : ℕ) (v : V) (i : I) :
    (unlimited B request start (t+1)).firstTime v i =
      if i ∈ (unlimited B request start t).seen v then (unlimited B request start t).firstTime v i else
        if ∃ u, request t i = some (u,v) then some (t+1) else (unlimited B request start t).firstTime v i := by
  change (update B request t (unlimited B request start t)
    (queues request t (unlimited B request start t))).firstTime v i = _
  simp only [update, unlimited_received]

theorem unlimited_previous_congr (B : ℕ) (left : Tape I V) (right : Tape J V)
    (startLeft : I → Option V) (startRight : J → Option V) (i : I) (j : J)
    (hstart : startLeft i = startRight j) (hrequest : ∀ t, left t i = right t j) (T : ℕ) (v : V) :
    (unlimited B left startLeft T).previous v i = (unlimited B right startRight T).previous v j := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [previous_succ, hrequest, ih,
      unlimited_seen_congr B left right startLeft startRight i j hstart hrequest T v]

theorem unlimited_firstTime_congr (B : ℕ) (left : Tape I V) (right : Tape J V)
    (startLeft : I → Option V) (startRight : J → Option V) (i : I) (j : J)
    (hstart : startLeft i = startRight j) (hrequest : ∀ t, left t i = right t j) (T : ℕ) (v : V) :
    (unlimited B left startLeft T).firstTime v i = (unlimited B right startRight T).firstTime v j := by
  induction T with
  | zero => simp only [unlimited, Capacity.run, initial, hstart]
  | succ T ih =>
    simp only [firstTime_succ, hrequest, ih,
      unlimited_seen_congr B left right startLeft startRight i j hstart hrequest T v]

theorem unlimited_seen_inactive (B : ℕ) (request : Tape J V) (start : J → Option V)
    (j : J) (hs : start j = none) (hr : ∀ t, request t j = none) (T : ℕ) (v : V) :
    j ∉ (unlimited B request start T).seen v := by simp [unlimited_seen, hs, hr]

theorem unlimited_location_inactive (B : ℕ) (request : Tape J V) (start : J → Option V)
    (j : J) (hs : start j = none) (hr : ∀ t, request t j = none) (T : ℕ) :
    (unlimited B request start T).location j = none := by
  rw [unlimited_location]
  induction T with
  | zero => exact hs
  | succ T ih => simp [idealPosition, hr, ih]

theorem unlimited_previous_inactive (B : ℕ) (request : Tape J V) (start : J → Option V)
    (j : J) (hr : ∀ t, request t j = none) (T : ℕ) (v : V) :
    (unlimited B request start T).previous v j = none := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [previous_succ, hr, ih, ite_self]

theorem unlimited_firstTime_inactive (B : ℕ) (request : Tape J V) (start : J → Option V)
    (j : J) (hs : start j = none) (hr : ∀ t, request t j = none) (T : ℕ) (v : V) :
    (unlimited B request start T).firstTime v j = none := by
  induction T with
  | zero => simp [unlimited, Capacity.run, initial, hs]
  | succ T ih => simp [firstTime_succ, hr, ih]

variable (embed : I → J) (hinj : Function.Injective embed)
variable (B : ℕ) (request : Tape I V) (start : I → Option V)
include hinj

theorem unlimited_location_embed (T : ℕ) (i : I) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).location (embed i) =
      (unlimited B request start T).location i :=
  (unlimited_location_congr B request (extendTape embed request) start (extendStart embed start) i (embed i)
    (start_embed embed hinj start i).symm (fun t => (tape_embed embed hinj request t i).symm) T).symm

theorem unlimited_seen_embed (T : ℕ) (v : V) (i : I) :
    embed i ∈ (unlimited B (extendTape embed request) (extendStart embed start) T).seen v ↔
      i ∈ (unlimited B request start T).seen v :=
  (unlimited_seen_congr B request (extendTape embed request) start (extendStart embed start) i (embed i)
    (start_embed embed hinj start i).symm (fun t => (tape_embed embed hinj request t i).symm) T v).symm

theorem unlimited_previous_embed (T : ℕ) (v : V) (i : I) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).previous v (embed i) =
      (unlimited B request start T).previous v i :=
  (unlimited_previous_congr B request (extendTape embed request) start (extendStart embed start) i (embed i)
    (start_embed embed hinj start i).symm (fun t => (tape_embed embed hinj request t i).symm) T v).symm

theorem unlimited_firstTime_embed (T : ℕ) (v : V) (i : I) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).firstTime v (embed i) =
      (unlimited B request start T).firstTime v i :=
  (unlimited_firstTime_congr B request (extendTape embed request) start (extendStart embed start) i (embed i)
    (start_embed embed hinj start i).symm (fun t => (tape_embed embed hinj request t i).symm) T v).symm

theorem image_eq_of_membership (small : Finset I) (large : Finset J)
    (hon : ∀ i, embed i ∈ large ↔ i ∈ small)
    (hoff : ∀ j, (¬ ∃ i, embed i = j) → j ∉ large) : large = small.image embed := by
  ext j
  constructor
  · intro hj
    by_cases he : ∃ i, embed i = j
    · obtain ⟨i,rfl⟩ := he
      exact mem_image.mpr ⟨i, (hon i).mp hj, rfl⟩
    · exact False.elim (hoff j he hj)
  · intro hj
    rcases mem_image.mp hj with ⟨i,hi,rfl⟩
    exact (hon i).mpr hi

theorem crossers_image (T : ℕ) (e : Sym2 V) :
    crossers (extendTape embed request) T e = (crossers request T e).image embed := by
  apply image_eq_of_membership embed hinj
  · intro i
    simp only [mem_crossers, tape_embed embed hinj]
  · intro j hj
    have hr : ∀ t, extendTape embed request t j = none := fun t => tape_outside embed request t j hj
    simp [mem_crossers, hr]

theorem good_iff (T : ℕ) : Good B (extendTape embed request) T ↔ Good B request T := by
  unfold Good
  simp only [crossers_image embed hinj, Finset.card_image_of_injective _ hinj]

theorem accepted_iff (T : ℕ) :
    Accepted B (extendTape embed request) (extendStart embed start) T ↔ Accepted B request start T := by
  rw [accepted_iff_good, accepted_iff_good, good_iff embed hinj]

theorem unlimited_users_image (T : ℕ) (e : Sym2 V) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).users e =
      ((unlimited B request start T).users e).image embed := by
  rw [unlimited_users, unlimited_users, crossers_image embed hinj]

theorem unlimited_location_outside (T : ℕ) (j : J) (hj : ¬ ∃ i, embed i = j) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).location j = none :=
  unlimited_location_inactive B _ _ j (start_outside embed start j hj)
    (fun t => tape_outside embed request t j hj) T

theorem unlimited_previous_outside (T : ℕ) (v : V) (j : J) (hj : ¬ ∃ i, embed i = j) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).previous v j = none :=
  unlimited_previous_inactive B _ _ j (fun t => tape_outside embed request t j hj) T v

theorem unlimited_firstTime_outside (T : ℕ) (v : V) (j : J) (hj : ¬ ∃ i, embed i = j) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).firstTime v j = none :=
  unlimited_firstTime_inactive B _ _ j (start_outside embed start j hj)
    (fun t => tape_outside embed request t j hj) T v

theorem unlimited_seen_image (T : ℕ) (v : V) :
    (unlimited B (extendTape embed request) (extendStart embed start) T).seen v =
      ((unlimited B request start T).seen v).image embed := by
  apply image_eq_of_membership embed hinj
  · intro i; exact unlimited_seen_embed embed hinj B request start T v i
  · intro j hj
    exact unlimited_seen_inactive B _ _ j (start_outside embed start j hj)
      (fun t => tape_outside embed request t j hj) T v

def residents {K : Type*} [Fintype K] (state : State K V) (v : V) : Finset K :=
  univ.filter (fun i => state.location i = some v)

theorem unlimited_residents_image (T : ℕ) (v : V) :
    residents (unlimited B (extendTape embed request) (extendStart embed start) T) v =
      (residents (unlimited B request start T) v).image embed := by
  apply image_eq_of_membership embed hinj
  · intro i
    simp only [residents, mem_filter, mem_univ, true_and,
      unlimited_location_embed embed hinj B request start T i]
  · intro j hj
    simp only [residents, mem_filter, mem_univ, true_and,
      unlimited_location_outside embed hinj B request start T j hj, reduceCtorEq, not_false_eq_true]

/-- On any accepted horizon, adding inactive token names does not affect
any stored predecessor, even if the full identifier order interleaves them. -/
theorem capped_previous_embed (T : ℕ) (hgood : Good B request T)
    (t : ℕ) (ht : t ≤ T) (v : V) (i : I) :
    (capped B (extendTape embed request) (extendStart embed start) t).previous v (embed i) =
      (capped B request start t).previous v i := by
  rw [capped_eq_unlimited_of_good B _ _ T ((good_iff embed hinj B request T).mpr hgood) t ht,
    capped_eq_unlimited_of_good B request start T hgood t ht,
    unlimited_previous_embed embed hinj B request start]

theorem capped_firstTime_embed (T : ℕ) (hgood : Good B request T)
    (t : ℕ) (ht : t ≤ T) (v : V) (i : I) :
    (capped B (extendTape embed request) (extendStart embed start) t).firstTime v (embed i) =
      (capped B request start t).firstTime v i := by
  rw [capped_eq_unlimited_of_good B _ _ T ((good_iff embed hinj B request T).mpr hgood) t ht,
    capped_eq_unlimited_of_good B request start T hgood t ht,
    unlimited_firstTime_embed embed hinj B request start]

theorem capped_location_embed (T : ℕ) (hgood : Good B request T)
    (t : ℕ) (ht : t ≤ T) (i : I) :
    (capped B (extendTape embed request) (extendStart embed start) t).location (embed i) =
      (capped B request start t).location i := by
  rw [capped_eq_unlimited_of_good B _ _ T ((good_iff embed hinj B request T).mpr hgood) t ht,
    capped_eq_unlimited_of_good B request start T hgood t ht,
    unlimited_location_embed embed hinj B request start]

theorem capped_seen_image (T : ℕ) (hgood : Good B request T)
    (t : ℕ) (ht : t ≤ T) (v : V) :
    (capped B (extendTape embed request) (extendStart embed start) t).seen v =
      ((capped B request start t).seen v).image embed := by
  rw [capped_eq_unlimited_of_good B _ _ T ((good_iff embed hinj B request T).mpr hgood) t ht,
    capped_eq_unlimited_of_good B request start T hgood t ht,
    unlimited_seen_image embed hinj B request start]

theorem capped_users_image (T : ℕ) (hgood : Good B request T)
    (t : ℕ) (ht : t ≤ T) (e : Sym2 V) :
    (capped B (extendTape embed request) (extendStart embed start) t).users e =
      ((capped B request start t).users e).image embed := by
  rw [capped_eq_unlimited_of_good B _ _ T ((good_iff embed hinj B request T).mpr hgood) t ht,
    capped_eq_unlimited_of_good B request start T hgood t ht,
    unlimited_users_image embed hinj B request start]

theorem capped_residents_image (T : ℕ) (hgood : Good B request T)
    (t : ℕ) (ht : t ≤ T) (v : V) :
    residents (capped B (extendTape embed request) (extendStart embed start) t) v =
      (residents (capped B request start t) v).image embed := by
  rw [capped_eq_unlimited_of_good B _ _ T ((good_iff embed hinj B request T).mpr hgood) t ht,
    capped_eq_unlimited_of_good B request start T hgood t ht,
    unlimited_residents_image embed hinj B request start]

end
end Congest.TokenExtension
