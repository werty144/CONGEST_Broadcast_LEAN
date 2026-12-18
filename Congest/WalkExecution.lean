import Congest.Capacity
import Congest.TracePaths

/-!
# Concrete capped token execution

Fixing the random choices of all tokens gives a request tape: at each time
each token either requests one directed edge or sends nothing. The execution
below forms ordered queues, transmits their first `B` token identifiers, drops
the remaining requesting tokens, and updates local first-arrival records.

The check is the slightly stronger implementable variant used in the phase
kernel: reject on a queue overflow or if the number of distinct token IDs
observed on an undirected edge exceeds `B`. The checked acceptance event is
proved equal to the event on the unlimited tapes, for every tape.
-/

noncomputable section

namespace Congest.WalkExecution

open Finset

variable {Token Vertex : Type*} [Fintype Token] [LinearOrder Token]
  [Fintype Vertex] [DecidableEq Vertex]

abbrev Tape (Token Vertex : Type*) := ℕ → Token → Option (Vertex × Vertex)

structure State (Token Vertex : Type*) where
  present : Finset Token
  users : Sym2 Vertex → Finset Token
  overflow : Bool
  seen : Vertex → Finset Token
  previous : Vertex → Token → Option Vertex
  location : Token → Option Vertex
  firstTime : Vertex → Token → Option ℕ

def initial (start : Token → Option Vertex) : State Token Vertex where
  present := univ
  users := fun _ => ∅
  overflow := false
  seen := fun v => univ.filter (fun i => start i = some v)
  previous := fun _ _ => none
  location := start
  firstTime := fun v i => if start i = some v then some 0 else none

def queues (request : Tape Token Vertex) (t : ℕ) (s : State Token Vertex)
    (e : Vertex × Vertex) : List Token :=
  (s.present.filter (fun i => request t i = some e)).sort (· ≤ ·)

@[simp] theorem mem_queues (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (e : Vertex × Vertex) (i : Token) :
    i ∈ queues request t s e ↔ i ∈ s.present ∧ request t i = some e := by
  simp [queues]

theorem queues_nodup (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (e : Vertex × Vertex) :
    (queues request t s e).Nodup := by
  exact Finset.sort_nodup _ _

def requested (request : Tape Token Vertex) (t : ℕ) (s : State Token Vertex)
    (e : Sym2 Vertex) : Finset Token :=
  s.present.filter (fun i => ∃ d, request t i = some d ∧ s(d.1, d.2) = e)

def received (request : Tape Token Vertex) (t : ℕ) (s : State Token Vertex)
    (sent : (Vertex × Vertex) → List Token) (v : Vertex) : Finset Token :=
  s.present.filter (fun i => ∃ u, request t i = some (u,v) ∧ i ∈ sent (u,v))

def update (B : ℕ) (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (sent : (Vertex × Vertex) → List Token) :
    State Token Vertex := by
  classical
  exact {
  present := s.present.filter (fun i =>
    match request t i with
    | none => True
    | some e => i ∈ sent e)
  users := fun e => s.users e ∪ requested request t s e
  overflow := s.overflow || decide (∃ e, B < (queues request t s e).length)
  seen := fun v => s.seen v ∪ received request t s sent v
  previous := fun v i => if i ∈ s.seen v then s.previous v i else
    match request t i with
    | none => s.previous v i
    | some (u,w) => if w = v ∧ i ∈ s.present ∧ i ∈ sent (u,w)
        then some u else s.previous v i
  location := fun i => if i ∈ s.present then
    match request t i with
    | none => s.location i
    | some (u,v) => if i ∈ sent (u,v) then some v else none
    else none
  firstTime := fun v i => if i ∈ s.seen v then s.firstTime v i else
    if i ∈ received request t s sent v then some (t+1) else s.firstTime v i }

def unlimited (B : ℕ) (request : Tape Token Vertex) (start : Token → Option Vertex) :
    ℕ → State Token Vertex :=
  Capacity.run (Capacity.unlimitedStep (queues request) (update B request)) (initial start)

def capped (B : ℕ) (request : Tape Token Vertex) (start : Token → Option Vertex) :
    ℕ → State Token Vertex :=
  Capacity.run (Capacity.cappedStep B (queues request) (update B request)) (initial start)

def crossers (request : Tape Token Vertex) (T : ℕ) (e : Sym2 Vertex) : Finset Token :=
  univ.filter (fun i => ∃ t < T, ∃ d, request t i = some d ∧ s(d.1,d.2) = e)

@[simp] theorem mem_crossers (request : Tape Token Vertex) (T : ℕ)
    (e : Sym2 Vertex) (i : Token) :
    i ∈ crossers request T e ↔ ∃ t < T, ∃ d,
      request t i = some d ∧ s(d.1,d.2) = e := by
  simp [crossers]

def Good (B : ℕ) (request : Tape Token Vertex) (T : ℕ) : Prop :=
  ∀ e, (crossers request T e).card ≤ B

def Accepted (B : ℕ) (request : Tape Token Vertex) (start : Token → Option Vertex)
    (T : ℕ) : Prop :=
  (capped B request start T).overflow = false ∧
    ∀ e, ((capped B request start T).users e).card ≤ B

theorem unlimitedStep_present (B : ℕ) (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) :
    (Capacity.unlimitedStep (queues request) (update B request) t s).present =
      s.present := by
  ext i
  simp only [Capacity.unlimitedStep, update, mem_filter, mem_queues]
  cases hi : request t i <;> simp [hi]

theorem unlimited_present (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) :
    (unlimited B request start t).present = univ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (Capacity.unlimitedStep (queues request) (update B request) t
      (unlimited B request start t)).present = univ
    rw [unlimitedStep_present, ih]

theorem crossers_succ (request : Tape Token Vertex) (t : ℕ) (e : Sym2 Vertex) :
    crossers request (t+1) e = crossers request t e ∪
      univ.filter (fun i => ∃ d, request t i = some d ∧ s(d.1,d.2) = e) := by
  ext i
  simp only [mem_crossers, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, d, hd⟩
    by_cases h : j < t
    · exact Or.inl ⟨j,h,d,hd⟩
    · have hjt : j = t := by omega
      subst j
      exact Or.inr ⟨d,hd⟩
  · rintro (⟨j,hj,d,hd⟩ | ⟨d,hd⟩)
    · exact ⟨j,by omega,d,hd⟩
    · exact ⟨t,by omega,d,hd⟩

theorem unlimited_users (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) (e : Sym2 Vertex) :
    (unlimited B request start t).users e = crossers request t e := by
  induction t with
  | zero => simp [unlimited, Capacity.run, initial, crossers]
  | succ t ih =>
    change (unlimited B request start t).users e ∪
      requested request t (unlimited B request start t) e = crossers request (t+1) e
    rw [ih, crossers_succ]
    simp [requested, unlimited_present]

theorem queue_bound_of_good (B : ℕ) (request : Tape Token Vertex) (T : ℕ)
    (hgood : Good B request T) (t : ℕ) (ht : t < T)
    (s : State Token Vertex) (e : Vertex × Vertex) :
    (queues request t s e).length ≤ B := by
  apply Capacity.queue_length_le_of_distinct_users _ (crossers request T s(e.1,e.2)) B
    (queues_nodup request t s e) _ (hgood _)
  intro i hi
  exact (mem_crossers request T _ i).mpr ⟨t,ht,e,(mem_queues _ _ _ _ _).mp hi |>.2,rfl⟩

theorem capped_eq_unlimited_of_good (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ) (hgood : Good B request T) :
    ∀ t ≤ T, capped B request start t = unlimited B request start t := by
  apply Capacity.capped_eq_unlimited_of_unlimited_bounds
  intro t ht e
  exact queue_bound_of_good B request T hgood t ht _ e

theorem capped_no_overflow_iff (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ) :
    (capped B request start T).overflow = false ↔
      ∀ t < T, ∀ e, (queues request t (capped B request start t) e).length ≤ B := by
  induction T with
  | zero => simp [capped, Capacity.run, initial]
  | succ T ih =>
    change ((capped B request start T).overflow ||
      decide (∃ e, B < (queues request T (capped B request start T) e).length)) = false ↔ _
    rw [Bool.or_eq_false_iff, ih, decide_eq_false_iff_not]
    constructor
    · rintro ⟨hprev,hlast⟩ t ht e
      by_cases h : t < T
      · exact hprev t h e
      · have hte : t = T := by omega
        subst t
        exact Nat.le_of_not_gt (fun hh => hlast ⟨e,hh⟩)
    · intro h
      exact ⟨fun t ht e => h t (by omega) e,
        fun ⟨e,he⟩ => (Nat.not_lt_of_ge (h T (by omega) e)) he⟩

theorem capped_eq_unlimited_of_no_overflow (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ)
    (hpass : (capped B request start T).overflow = false) :
    ∀ t ≤ T, capped B request start t = unlimited B request start t := by
  apply Capacity.capped_eq_unlimited_of_capped_bounds
  exact (capped_no_overflow_iff B request start T).mp hpass

/-- The concrete local counters and overflow flag realize exactly the strict
distinct-token acceptance event, on every random tape. -/
theorem accepted_iff_good (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ) :
    Accepted B request start T ↔ Good B request T := by
  constructor
  · rintro ⟨hpass,husers⟩ e
    have heq := capped_eq_unlimited_of_no_overflow B request start T hpass T le_rfl
    have he := husers e
    rw [heq, unlimited_users] at he
    exact he
  · intro hgood
    constructor
    · apply (capped_no_overflow_iff B request start T).mpr
      intro t ht e
      exact queue_bound_of_good B request T hgood t ht _ e
    · intro e
      rw [capped_eq_unlimited_of_good B request start T hgood T le_rfl,
        unlimited_users]
      exact hgood e

theorem seen_mono_step (B : ℕ) (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (sent : (Vertex × Vertex) → List Token) (v : Vertex) :
    s.seen v ⊆ (update B request t s sent).seen v := by
  exact Finset.subset_union_left

/-- Once created, a local predecessor record is immutable. -/
theorem previous_immutable_step (B : ℕ) (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (sent : (Vertex × Vertex) → List Token) (v : Vertex)
    (i : Token) (hseen : i ∈ s.seen v) :
    (update B request t s sent).previous v i = s.previous v i := by
  simp [update, hseen]

/-- The first delivered arrival stores precisely its sender. -/
theorem previous_first_delivery (B : ℕ) (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (sent : (Vertex × Vertex) → List Token) (u v : Vertex)
    (i : Token) (hunseen : i ∉ s.seen v) (hpresent : i ∈ s.present)
    (hrequest : request t i = some (u,v)) (hsent : i ∈ sent (u,v)) :
    (update B request t s sent).previous v i = some u := by
  simp [update, hunseen, hrequest, hpresent, hsent]

theorem unlimited_received (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) (v : Vertex) (i : Token) :
    i ∈ received request t (unlimited B request start t)
      (queues request t (unlimited B request start t)) v ↔
      ∃ u, request t i = some (u,v) := by
  simp [received, unlimited_present]

/-- The local seen set is precisely the origin plus all delivered arrivals. -/
theorem unlimited_seen (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) (v : Vertex) (i : Token) :
    i ∈ (unlimited B request start t).seen v ↔
      start i = some v ∨ ∃ j < t, ∃ u, request j i = some (u,v) := by
  induction t with
  | zero => simp [unlimited, Capacity.run, initial]
  | succ t ih =>
    change i ∈ (unlimited B request start t).seen v ∪
      received request t (unlimited B request start t)
        (queues request t (unlimited B request start t)) v ↔ _
    rw [mem_union, ih, unlimited_received]
    constructor
    · rintro ((hstart | ⟨j,hj,u,hu⟩) | ⟨u,hu⟩)
      · exact Or.inl hstart
      · exact Or.inr ⟨j,by omega,u,hu⟩
      · exact Or.inr ⟨t,by omega,u,hu⟩
    · rintro (hstart | ⟨j,hj,u,hu⟩)
      · exact Or.inl (Or.inl hstart)
      · by_cases h : j < t
        · exact Or.inl (Or.inr ⟨j,h,u,hu⟩)
        · have hjt : j = t := by omega
          subst j
          exact Or.inr ⟨u,hu⟩

/-- A created local record remains unchanged for the rest of the execution. -/
theorem unlimited_records_persist (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t T : ℕ) (ht : t ≤ T)
    (v : Vertex) (i : Token) (hseen : i ∈ (unlimited B request start t).seen v) :
    i ∈ (unlimited B request start T).seen v ∧
      (unlimited B request start T).previous v i =
        (unlimited B request start t).previous v i := by
  induction T, ht using Nat.le_induction with
  | base => exact ⟨hseen,rfl⟩
  | succ T ht ih =>
    constructor
    · exact seen_mono_step B request T (unlimited B request start T)
        (queues request T (unlimited B request start T)) v ih.1
    · exact (previous_immutable_step B request T (unlimited B request start T)
        (queues request T (unlimited B request start T)) v i ih.1).trans ih.2

theorem unlimited_previous_origin (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ) (v : Vertex) (i : Token)
    (hstart : start i = some v) :
    (unlimited B request start T).previous v i = none := by
  have hs : i ∈ (unlimited B request start 0).seen v := by
    simp [unlimited, Capacity.run, initial, hstart]
  exact (unlimited_records_persist B request start 0 T (Nat.zero_le T) v i hs).2

theorem unlimited_time_persist (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t T : ℕ) (ht : t ≤ T)
    (v : Vertex) (i : Token) (hseen : i ∈ (unlimited B request start t).seen v) :
    (unlimited B request start T).firstTime v i = (unlimited B request start t).firstTime v i := by
  induction T, ht using Nat.le_induction with
  | base => rfl
  | succ T ht ih =>
    have hs := (unlimited_records_persist B request start t T ht v i hseen).1
    change (if i ∈ (unlimited B request start T).seen v then _ else _) = _
    rw [if_pos hs]
    exact ih

theorem unlimited_time_origin (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ) (v : Vertex) (i : Token)
    (hstart : start i = some v) :
    (unlimited B request start T).firstTime v i = some 0 := by
  have hs : i ∈ (unlimited B request start 0).seen v := by
    simp [unlimited,Capacity.run,initial,hstart]
  rw [unlimited_time_persist B request start 0 T (Nat.zero_le T) v i hs]
  simp [unlimited,Capacity.run,initial,hstart]

theorem unlimited_time_first_request (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t T : ℕ) (ht : t < T)
    (u v : Vertex) (i : Token) (hstart : start i ≠ some v)
    (hearlier : ∀ j < t, ∀ w, request j i ≠ some (w,v))
    (hrequest : request t i = some (u,v)) :
    (unlimited B request start T).firstTime v i = some (t+1) := by
  have hunseen : i ∉ (unlimited B request start t).seen v := by
    rw [unlimited_seen]
    rintro (h | ⟨j,hj,w,hw⟩)
    · exact hstart h
    · exact hearlier j hj w hw
  have hpresent : i ∈ (unlimited B request start t).present := by simp [unlimited_present]
  have hsent : i ∈ queues request t (unlimited B request start t) (u,v) :=
    (mem_queues _ _ _ _ _).mpr ⟨hpresent,hrequest⟩
  have hrec : i ∈ received request t (unlimited B request start t)
      (queues request t (unlimited B request start t)) v :=
    mem_filter.mpr ⟨hpresent,⟨u,hrequest,hsent⟩⟩
  have htime : (unlimited B request start (t+1)).firstTime v i = some (t+1) := by
    change (if i ∈ (unlimited B request start t).seen v then _ else
      if i ∈ received request t (unlimited B request start t)
        (queues request t (unlimited B request start t)) v then _ else _) = _
    rw [if_neg hunseen,if_pos hrec]
  have hseen : i ∈ (unlimited B request start (t+1)).seen v :=
    (unlimited_seen B request start (t+1) v i).mpr (Or.inr ⟨t,by omega,u,hrequest⟩)
  exact (unlimited_time_persist B request start (t+1) T (by omega) v i hseen).trans htime

theorem unlimited_previous_first_request (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t T : ℕ) (ht : t < T)
    (u v : Vertex) (i : Token) (hstart : start i ≠ some v)
    (hearlier : ∀ j < t, ∀ w, request j i ≠ some (w,v))
    (hrequest : request t i = some (u,v)) :
    (unlimited B request start T).previous v i = some u := by
  have hunseen : i ∉ (unlimited B request start t).seen v := by
    rw [unlimited_seen]
    rintro (h | ⟨j,hj,w,hw⟩)
    · exact hstart h
    · exact hearlier j hj w hw
  have hpresent : i ∈ (unlimited B request start t).present := by
    simp [unlimited_present]
  have hsent : i ∈ queues request t (unlimited B request start t) (u,v) := by
    exact (mem_queues _ _ _ _ _).mpr ⟨hpresent,hrequest⟩
  have hfirst : (unlimited B request start (t+1)).previous v i = some u :=
    previous_first_delivery B request t (unlimited B request start t)
      (queues request t (unlimited B request start t)) u v i
      hunseen hpresent hrequest hsent
  have hseen : i ∈ (unlimited B request start (t+1)).seen v :=
    (unlimited_seen B request start (t+1) v i).mpr (Or.inr ⟨t,by omega,u,hrequest⟩)
  exact ((unlimited_records_persist B request start (t+1) T (by omega) v i hseen).2).trans hfirst

/-- On a coherent walk tape, the actual stored predecessor is the sender on
the first visit used by the loop-erasure proof. Future visits cannot change it. -/
theorem unlimited_previous_eq_first_arrival (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T length : ℕ) (hlen : length ≤ T)
    (trace : ℕ → Vertex) (i : Token) (hstart : start i = some (trace 0))
    (htape : ∀ t < length, request t i = some (trace t, trace (t+1)))
    (v : Vertex) (hvisited : v ∈ FirstArrival.Visited trace length)
    (hne : v ≠ trace 0) :
    (unlimited B request start T).previous v i =
      some (FirstArrival.predecessor trace length v) := by
  have hk := FirstArrival.firstVisit_spec hvisited
  have hkpos := FirstArrival.firstVisit_pos hvisited hne
  let k := FirstArrival.firstVisit trace length v
  have hklen : k ≤ length := hk.1
  have hkvalue : trace k = v := hk.2
  have hkpositive : 0 < k := hkpos
  apply unlimited_previous_first_request B request start (k-1) T (by omega)
    (trace (k-1)) v i
  · intro h
    exact hne ((Option.some.inj (h.symm.trans hstart)))
  · intro j hj w hw
    have hjlen : j < length := by omega
    have hr := htape j hjlen
    have heq : trace (j+1) = v := (Prod.mk.inj (Option.some.inj (hr.symm.trans hw))).2
    have hkmin := FirstArrival.firstVisit_le_of_visit (by omega : j+1 ≤ length) heq
    change k ≤ j+1 at hkmin
    omega
  · have hr := htape (k-1) (by omega)
    simpa only [Nat.sub_add_cancel hkpositive, hkvalue] using hr

/-- Accepted capped executions have the same physically stored first-arrival
records, on every tape satisfying the displayed walk-prefix condition. -/
theorem accepted_previous_eq_first_arrival (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T length : ℕ) (hlen : length ≤ T)
    (haccepted : Accepted B request start T)
    (trace : ℕ → Vertex) (i : Token) (hstart : start i = some (trace 0))
    (htape : ∀ t < length, request t i = some (trace t, trace (t+1)))
    (v : Vertex) (hvisited : v ∈ FirstArrival.Visited trace length)
    (hne : v ≠ trace 0) :
    (capped B request start T).previous v i =
      some (FirstArrival.predecessor trace length v) := by
  rw [capped_eq_unlimited_of_no_overflow B request start T haccepted.1 T le_rfl]
  exact unlimited_previous_eq_first_arrival B request start T length hlen trace i
    hstart htape v hvisited hne

/-- Position obtained by executing the fixed request tape without losses. -/
def idealPosition (request : Tape Token Vertex) (start : Token → Option Vertex) :
    ℕ → Token → Option Vertex
  | 0, i => start i
  | t+1, i => match request t i with
    | none => idealPosition request start t i
    | some (_,v) => some v

theorem unlimited_location (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) (i : Token) :
    (unlimited B request start t).location i = idealPosition request start t i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (update B request t (unlimited B request start t)
      (queues request t (unlimited B request start t))).location i = _
    cases hr : request t i with
    | none => simp [update, unlimited_present, hr, idealPosition, ih]
    | some e =>
      rcases e with ⟨u,v⟩
      simp [update, unlimited_present, hr, idealPosition]

/-- Every surviving token has exactly the position prescribed by its tape,
including in rejected executions where other tokens were dropped. -/
theorem capped_survivor_location (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) (i : Token)
    (hpresent : i ∈ (capped B request start t).present) :
    (capped B request start t).location i = idealPosition request start t i := by
  classical
  induction t with
  | zero => rfl
  | succ t ih =>
    change i ∈ (update B request t (capped B request start t)
      (Capacity.cap B (queues request t (capped B request start t)))).present at hpresent
    have hp : i ∈ (capped B request start t).present := (mem_filter.mp hpresent).1
    have hi := ih hp
    change (update B request t (capped B request start t)
      (Capacity.cap B (queues request t (capped B request start t)))).location i = _
    cases hr : request t i with
    | none => simp [update, hp, hr, idealPosition, hi]
    | some e =>
      rcases e with ⟨u,v⟩
      have hsent : i ∈ Capacity.cap B (queues request t (capped B request start t)) (u,v) := by
        simpa [update, hr] using (mem_filter.mp hpresent).2
      simp [update, hp, hr, hsent, idealPosition]

theorem update_location_seen (B : ℕ) (request : Tape Token Vertex) (t : ℕ)
    (s : State Token Vertex) (sent : (Vertex × Vertex) → List Token)
    (hprev : ∀ i v, s.location i = some v → i ∈ s.seen v)
    (i : Token) (v : Vertex) (hloc : (update B request t s sent).location i = some v) :
    i ∈ (update B request t s sent).seen v := by
  classical
  by_cases hp : i ∈ s.present
  · cases hr : request t i with
    | none =>
      have hl : s.location i = some v := by simpa [update,hp,hr] using hloc
      exact Finset.mem_union_left _ (hprev i v hl)
    | some d =>
      rcases d with ⟨u,w⟩
      by_cases hs : i ∈ sent (u,w)
      · have hw : w = v := by simpa [update,hp,hr,hs] using hloc
        subst w
        apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hp,⟨u,hr,hs⟩⟩
      · simp [update,hp,hr,hs] at hloc
  · simp [update,hp] at hloc

/-- A token at a vertex is present in that vertex's locally received-ID set. -/
theorem capped_location_seen (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (t : ℕ) (i : Token) (v : Vertex)
    (hloc : (capped B request start t).location i = some v) :
    i ∈ (capped B request start t).seen v := by
  induction t generalizing i v with
  | zero => simpa [capped,Capacity.run,initial] using hloc
  | succ t ih =>
    exact update_location_seen B request t (capped B request start t)
      (Capacity.cap B (queues request t (capped B request start t))) ih i v hloc

/-- A tape is locally coherent when each request is made at the token's
current vertex. This holds for graph-walk trajectories and route tapes. -/
def LocallyCoherent (request : Tape Token Vertex) (start : Token → Option Vertex)
    (T : ℕ) : Prop :=
  ∀ t < T, ∀ i u v, request t i = some (u,v) →
    idealPosition request start t i = some u

/-- Thus the concrete directed queue contains only tokens resident at its
tail; queue formation is a local operation even on executions that reject. -/
theorem queued_token_at_sender (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T : ℕ) (hlocal : LocallyCoherent request start T)
    (t : ℕ) (ht : t < T) (u v : Vertex) (i : Token)
    (hqueue : i ∈ queues request t (capped B request start t) (u,v)) :
    (capped B request start t).location i = some u := by
  obtain ⟨hp,hr⟩ := (mem_queues request t _ (u,v) i).mp hqueue
  rw [capped_survivor_location B request start t i hp]
  exact hlocal t ht i u v hr

def localPredecessor (s : State Token Vertex) (i : Token) (v : Vertex) : Vertex :=
  (s.previous v i).getD v

theorem accepted_localPredecessor_eq (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T length : ℕ) (hlen : length ≤ T)
    (haccepted : Accepted B request start T)
    (trace : ℕ → Vertex) (i : Token) (hstart : start i = some (trace 0))
    (htape : ∀ t < length, request t i = some (trace t,trace (t+1)))
    (v : Vertex) (hvisited : v ∈ FirstArrival.Visited trace length) :
    localPredecessor (capped B request start T) i v =
      FirstArrival.predecessor trace length v := by
  by_cases hroot : v = trace 0
  · subst v
    unfold localPredecessor
    rw [capped_eq_unlimited_of_no_overflow B request start T haccepted.1 T le_rfl,
      unlimited_previous_origin B request start T (trace 0) i hstart,
      FirstArrival.predecessor_source]
    rfl
  · unfold localPredecessor
    rw [accepted_previous_eq_first_arrival B request start T length hlen haccepted
      trace i hstart htape v hvisited hroot]
    rfl

omit [Fintype Token] [LinearOrder Token] [Fintype Vertex] [DecidableEq Vertex] in
theorem follows_congr_on_support {G : SimpleGraph Vertex} {u v : Vertex}
    {p : G.Walk u v} {pred next : Vertex → Vertex}
    (hfollow : FirstArrival.Follows pred p)
    (heq : ∀ w ∈ p.support, pred w = next w) : FirstArrival.Follows next p := by
  induction hfollow with
  | nil u => exact .nil u
  | @cons u v w h p hp hf ih =>
    apply FirstArrival.Follows.cons
    · exact (heq u (by simp)).symm.trans hp
    · apply ih
      intro x hx
      exact heq x (by simp [hx])

omit [Fintype Token] [LinearOrder Token] [Fintype Vertex] [DecidableEq Vertex] in
/-- Immutable deterministic predecessor records prescribe a unique walk to
their fixed root. No choice of loop-erasure witness affects the installed path. -/
theorem follows_unique {G : SimpleGraph Vertex} {pred : Vertex → Vertex}
    (root : Vertex) (hroot : pred root = root) {u : Vertex}
    {p q : G.Walk u root} (hp : FirstArrival.Follows pred p)
    (hq : FirstArrival.Follows pred q) : p = q := by
  induction p with
  | nil =>
    cases hq with
    | nil => rfl
    | @cons _ v _ h q hpred htail =>
      exact False.elim (h.ne (hroot.symm.trans hpred))
  | @cons u v root h p ih =>
    cases hp with
    | cons hp hpt =>
      cases hq with
      | nil => exact False.elim (h.ne (hroot.symm.trans hp))
      | @cons _ w _ h' q hq hqt =>
        have hvw : v = w := hp.symm.trans hq
        cases hvw
        have htail : p = q := ih hroot hpt hqt
        subst q
        rfl

/-- Every accepted successful walk installs an actual simple graph path
whose acknowledgement steps are prescribed by the locally stored pointers.
This assertion is deterministic and applies to every coherent tape. -/
theorem accepted_local_path (B : ℕ) (request : Tape Token Vertex)
    (start : Token → Option Vertex) (T length : ℕ) (hlen : length ≤ T)
    (haccepted : Accepted B request start T)
    (G : SimpleGraph Vertex) (trace : ℕ → Vertex) (i : Token)
    (hstart : start i = some (trace 0))
    (htape : ∀ t < length, request t i = some (trace t,trace (t+1)))
    (hwalk : ∀ t < length, G.Adj (trace t) (trace (t+1)))
    (v : Vertex) (hvisited : v ∈ FirstArrival.Visited trace length) :
    ∃ p : G.Walk v (trace 0), p.IsPath ∧ p.length ≤ length ∧
      FirstArrival.Follows (localPredecessor (capped B request start T) i) p ∧
      (∀ e ∈ p.edges, e ∈ FirstArrival.Traversed trace length) := by
  obtain ⟨p,hp,hplen,hsupport,hfollow⟩ :=
    FirstArrival.first_arrival_path trace length hwalk v hvisited
  refine ⟨p,hp,hplen,?_,?_⟩
  · apply follows_congr_on_support hfollow
    intro w hw
    have hwvisit := hsupport w hw
    by_cases hroot : w = trace 0
    · subst w
      rw [FirstArrival.predecessor_source]
      unfold localPredecessor
      rw [capped_eq_unlimited_of_no_overflow B request start T haccepted.1 T le_rfl,
        unlimited_previous_origin B request start T (trace 0) i hstart]
      rfl
    · unfold localPredecessor
      rw [accepted_previous_eq_first_arrival B request start T length hlen haccepted
        trace i hstart htape w hwvisit hroot]
      rfl
  · exact hfollow.edges_allowed (trace 0) (FirstArrival.Visited trace length)
      (FirstArrival.Traversed trace length) (FirstArrival.predecessor_source trace length)
      (fun _ hu hne => FirstArrival.predecessor_edge_traversed hu hne) hsupport

end Congest.WalkExecution
