import Congest.WalkExecution

/-!
# Acknowledgement and finalization routes

Successful tokens acknowledge along their simple predecessor paths. Retained
tokens then finalize the reverse paths. This file gives their actual capped
message execution, endpoint delivery, and immutable local pointer records.
Both stages inherit the original edge-user bound because each route edge
belongs to the same token's sampled walk.
-/

noncomputable section

namespace Congest.RouteExecution

open Finset WalkExecution

variable {Token Vertex : Type*} [Fintype Token] [LinearOrder Token]
  [Fintype Vertex] [DecidableEq Vertex]

def tape (active : Finset Token) (length : Token → ℕ) (position : Token → ℕ → Vertex) :
    Tape Token Vertex := fun t i =>
  if i ∈ active ∧ t < length i then some (position i t, position i (t+1)) else none

def start (active : Finset Token) (position : Token → ℕ → Vertex) : Token → Option Vertex :=
  fun i => if i ∈ active then some (position i 0) else none

theorem idealPosition_active (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (i : Token) (hi : i ∈ active) (t : ℕ) :
    idealPosition (tape active length position) (start active position) t i =
      some (position i (min t (length i))) := by
  induction t with
  | zero => simp [idealPosition, start, hi]
  | succ t ih =>
    by_cases ht : t < length i
    · simp [idealPosition, tape, hi, ht, Nat.min_eq_left (by omega : t+1 ≤ length i)]
    · have hle : length i ≤ t := Nat.le_of_not_gt ht
      simp [idealPosition, tape, hi, ht, ih, Nat.min_eq_right hle,
        Nat.min_eq_right (by omega : length i ≤ t+1)]

theorem idealPosition_inactive (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (i : Token) (hi : i ∉ active) (t : ℕ) :
    idealPosition (tape active length position) (start active position) t i = none := by
  induction t with
  | zero => simp [idealPosition, start, hi]
  | succ t ih => simp [idealPosition, tape, hi, ih]

theorem locally_coherent (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ) :
    LocallyCoherent (tape active length position) (start active position) T := by
  intro t _ i u v hr
  unfold tape at hr
  split_ifs at hr with h
  · have heq := Option.some.inj hr
    rw [idealPosition_active active length position i h.1 t,
      Nat.min_eq_left (Nat.le_of_lt h.2), (Prod.mk.inj heq).1]

def edgeUsers (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (e : Sym2 Vertex) : Finset Token :=
  active.filter (fun i => ∃ t < length i, s(position i t,position i (t+1)) = e)

theorem crossers_subset (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ) (e : Sym2 Vertex) :
    crossers (tape active length position) T e ⊆ edgeUsers active length position e := by
  intro i hi
  obtain ⟨t,_,d,hr,he⟩ := (mem_crossers _ _ _ _).mp hi
  unfold tape at hr
  split_ifs at hr with h
  · have hd := Option.some.inj hr
    subst d
    exact mem_filter.mpr ⟨h.1,⟨t,h.2,he⟩⟩

theorem good_of_edgeUsers (B : ℕ) (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ)
    (hbound : ∀ e, (edgeUsers active length position e).card ≤ B) :
    Good B (tape active length position) T := by
  intro e
  exact (card_le_card (crossers_subset active length position T e)).trans (hbound e)

/-- All active messages are delivered to the route endpoint within the
maximum route length under the distinct-edge-user bound. -/
theorem delivered (B : ℕ) (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ)
    (hbound : ∀ e, (edgeUsers active length position e).card ≤ B)
    (i : Token) (hi : i ∈ active) (hlen : length i ≤ T) :
    (capped B (tape active length position) (start active position) T).location i =
      some (position i (length i)) := by
  rw [capped_eq_unlimited_of_good B _ _ T
      (good_of_edgeUsers B active length position T hbound) T le_rfl,
    unlimited_location, idealPosition_active active length position i hi T,
    Nat.min_eq_right hlen]

/-- For a route without repeated vertices, each local backwards pointer is
exactly the preceding route vertex. This is the forward pointer toward blue
created by an acknowledgement travelling from blue to its origin. -/
theorem local_pointer (B : ℕ) (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ)
    (hbound : ∀ e, (edgeUsers active length position e).card ≤ B)
    (i : Token) (hi : i ∈ active) (hlen : length i ≤ T)
    (hsimple : Set.InjOn (position i) {t | t ≤ length i})
    (k : ℕ) (hk : 0 < k) (hklen : k ≤ length i) :
    (capped B (tape active length position) (start active position) T).previous
      (position i k) i = some (position i (k-1)) := by
  rw [capped_eq_unlimited_of_good B _ _ T
    (good_of_edgeUsers B active length position T hbound) T le_rfl]
  apply unlimited_previous_first_request B _ _ (k-1) T (by omega)
    (position i (k-1)) (position i k) i
  · intro h
    have heq : position i 0 = position i k := by
      simpa [start, hi] using h
    have hzero : 0 = k := hsimple (by simp) hklen heq
    omega
  · intro j hj w hr
    have hjlen : j < length i := by omega
    have heq : position i (j+1) = position i k := by
      have h := Option.some.inj (show some (position i j,position i (j+1)) = some (w,position i k) by
        simpa [tape,hi,hjlen] using hr)
      exact (Prod.mk.inj h).2
    have htime : j+1 = k := hsimple (by simp only [Set.mem_setOf_eq]; omega) hklen heq
    omega
  · simp [tape,hi,show k-1 < length i by omega,Nat.sub_add_cancel hk]

/-- At the end of a route, its actual local ID records occur exactly at the
vertices visited by that active token, with no records for inactive IDs. -/
theorem seen_iff (B : ℕ) (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ)
    (hbound : ∀ e, (edgeUsers active length position e).card ≤ B)
    (i : Token) (hlen : length i ≤ T) (v : Vertex) :
    i ∈ (capped B (tape active length position) (start active position) T).seen v ↔
      i ∈ active ∧ ∃ k ≤ length i, position i k = v := by
  rw [capped_eq_unlimited_of_good B _ _ T
      (good_of_edgeUsers B active length position T hbound) T le_rfl,
    unlimited_seen]
  constructor
  · rintro (hs | ⟨j,hj,u,hr⟩)
    · unfold start at hs
      split_ifs at hs with hi
      exact ⟨hi,0,Nat.zero_le _,Option.some.inj hs⟩
    · unfold tape at hr
      split_ifs at hr with h
      exact ⟨h.1,j+1,by omega,(Prod.mk.inj (Option.some.inj hr)).2⟩
  · rintro ⟨hi,k,hk,hkv⟩
    by_cases hz : k = 0
    · subst k
      exact Or.inl (by simp [start,hi,hkv])
    · apply Or.inr
      refine ⟨k-1,by omega,position i (k-1),?_⟩
      have hkpos : 0 < k := Nat.pos_of_ne_zero hz
      simp [tape,hi,show k-1 < length i by omega,Nat.sub_add_cancel hkpos,hkv]

/-- A simple route's first-arrival clock is precisely its hop index. -/
theorem local_time (B : ℕ) (active : Finset Token) (length : Token → ℕ)
    (position : Token → ℕ → Vertex) (T : ℕ)
    (hbound : ∀ e, (edgeUsers active length position e).card ≤ B)
    (i : Token) (hi : i ∈ active) (hlen : length i ≤ T)
    (hsimple : Set.InjOn (position i) {t | t ≤ length i})
    (k : ℕ) (hk : k ≤ length i) :
    (capped B (tape active length position) (start active position) T).firstTime
      (position i k) i = some k := by
  rw [capped_eq_unlimited_of_good B _ _ T
    (good_of_edgeUsers B active length position T hbound) T le_rfl]
  cases k with
  | zero =>
    apply unlimited_time_origin
    simp [start,hi]
  | succ k =>
    apply unlimited_time_first_request B _ _ k T (by omega)
      (position i k) (position i (k+1)) i
    · intro h
      have heq : position i 0 = position i (k+1) := by simpa [start,hi] using h
      have hz : 0 = k+1 := hsimple (by simp) hk heq
      omega
    · intro j hj w hr
      have hjlen : j < length i := by omega
      have heq : position i (j+1) = position i (k+1) := by
        have h := Option.some.inj (show some (position i j,position i (j+1)) =
            some (w,position i (k+1)) by simpa [tape,hi,hjlen] using hr)
        exact (Prod.mk.inj h).2
      have htime : j+1 = k+1 := hsimple (by simp only [Set.mem_setOf_eq]; omega) hk heq
      omega
    · simp [tape,hi,show k < length i by omega]

variable {G : SimpleGraph Vertex} {source target : Token → Vertex}

omit [Fintype Token] [LinearOrder Token] [Fintype Vertex] [DecidableEq Vertex] in
/-- Acknowledgement tape steps are precisely applications of the stored
local predecessor when the route follows those records. -/
theorem follows_getVert {u v : Vertex} {p : G.Walk u v} {pred : Vertex → Vertex}
    (hf : FirstArrival.Follows pred p) (t : ℕ) (ht : t < p.length) :
    pred (p.getVert t) = p.getVert (t+1) := by
  induction hf generalizing t with
  | nil u => simp at ht
  | @cons u v w h p hp hf ih =>
    cases t with
    | zero => simpa using hp
    | succ t =>
      exact ih t (by simpa using ht)

omit [Fintype Token] [LinearOrder Token] [Fintype Vertex] [DecidableEq Vertex] in
theorem consecutive_edge_mem {u v : Vertex} (p : G.Walk u v) (t : ℕ) (ht : t < p.length) :
    s(p.getVert t,p.getVert (t+1)) ∈ p.edges := by
  induction p generalizing t with
  | nil => simp at ht
  | cons h p ih =>
    cases t with
    | zero => simp
    | succ t =>
      have he := ih t (by simpa using ht)
      simpa only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.edges_cons,
        List.mem_cons] using Or.inr he

omit [Fintype Token] [LinearOrder Token] [Fintype Vertex] [DecidableEq Vertex] in
theorem edge_mem_iff_step {u v : Vertex} (p : G.Walk u v) (e : Sym2 Vertex) :
    e ∈ p.edges ↔ ∃ t < p.length, s(p.getVert t,p.getVert (t+1)) = e := by
  constructor
  · induction p with
    | nil => simp
    | @cons u v w hadj p ih =>
      intro he
      simp only [SimpleGraph.Walk.edges_cons,List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨0,by simp,by simp⟩
      · obtain ⟨t,ht,he⟩ := ih he
        exact ⟨t+1,by simpa using Nat.succ_lt_succ ht,by simpa using he⟩
  · rintro ⟨t,ht,rfl⟩
    exact consecutive_edge_mem p t ht

omit [Fintype Token] [LinearOrder Token] [Fintype Vertex] [DecidableEq Vertex] in
theorem mem_support_iff_getVert {u v : Vertex} (p : G.Walk u v) (w : Vertex) :
    w ∈ p.support ↔ ∃ k ≤ p.length, p.getVert k = w := by
  constructor
  · induction p with
    | nil => intro hw; simp only [SimpleGraph.Walk.support_nil,List.mem_singleton] at hw
             exact ⟨0,le_rfl,hw.symm⟩
    | @cons u v z hadj p ih =>
      intro hw
      simp only [SimpleGraph.Walk.support_cons,List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨0,Nat.zero_le _,by simp⟩
      · obtain ⟨k,hk,hkv⟩ := ih hw
        exact ⟨k+1,by simpa using Nat.succ_le_succ hk,by simpa using hkv⟩
  · rintro ⟨k,_,rfl⟩
    exact p.getVert_mem_support k

def pathUsers (active : Finset Token) (paths : ∀ i, G.Walk (source i) (target i))
    (e : Sym2 Vertex) : Finset Token := active.filter (fun i => e ∈ (paths i).edges)

theorem path_edgeUsers_subset (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (e : Sym2 Vertex) :
    edgeUsers active (fun i => (paths i).length) (fun i => (paths i).getVert) e ⊆
      pathUsers active paths e := by
  intro i hi
  obtain ⟨hia,t,ht,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hia,he ▸ consecutive_edge_mem (paths i) t ht⟩

theorem path_crossers_eq (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hlen : ∀ i ∈ active, (paths i).length ≤ T) (e : Sym2 Vertex) :
    WalkExecution.crossers (tape active (fun i => (paths i).length) (fun i => (paths i).getVert)) T e =
      pathUsers active paths e := by
  ext i
  constructor
  · intro hi
    exact path_edgeUsers_subset active paths e
      (crossers_subset active (fun i => (paths i).length) (fun i => (paths i).getVert) T e hi)
  · intro hi
    obtain ⟨hia,hie⟩ := mem_filter.mp hi
    obtain ⟨t,ht,he⟩ := (edge_mem_iff_step (paths i) e).mp hie
    exact (mem_crossers _ _ _ _).mpr ⟨t,ht.trans_le (hlen i hia),
      ((paths i).getVert t,(paths i).getVert (t+1)),by simp [tape,hia,ht],he⟩

/-- Actual edge-user counters after a fitting route execution are exactly
the tokens whose paths contain that edge. -/
theorem path_users_eq (B : ℕ) (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hbound : ∀ e, (pathUsers active paths e).card ≤ B)
    (hlen : ∀ i ∈ active, (paths i).length ≤ T) (e : Sym2 Vertex) :
    (capped B (tape active (fun i => (paths i).length) (fun i => (paths i).getVert))
      (start active (fun i => (paths i).getVert)) T).users e = pathUsers active paths e := by
  have hg : Good B (tape active (fun i => (paths i).length) (fun i => (paths i).getVert)) T := by
    intro e
    rw [path_crossers_eq active paths T hlen e]
    exact hbound e
  rw [capped_eq_unlimited_of_good B _ _ T hg T le_rfl,unlimited_users,
    path_crossers_eq active paths T hlen e]

/-- The same capped physical protocol delivers all acknowledgements along
their graph paths. The hypothesis is exactly distinct-token path congestion. -/
theorem paths_delivered (B : ℕ) (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hbound : ∀ e, (pathUsers active paths e).card ≤ B)
    (i : Token) (hi : i ∈ active) (hlen : (paths i).length ≤ T) :
    (capped B (tape active (fun i => (paths i).length) (fun i => (paths i).getVert))
      (start active (fun i => (paths i).getVert)) T).location i = some (target i) := by
  have hb : ∀ e, (edgeUsers active (fun i => (paths i).length)
      (fun i => (paths i).getVert) e).card ≤ B := fun e =>
    (card_le_card (path_edgeUsers_subset active paths e)).trans (hbound e)
  simpa using delivered B active _ _ T hb i hi hlen

theorem path_local_pointer (B : ℕ) (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hbound : ∀ e, (pathUsers active paths e).card ≤ B)
    (i : Token) (hi : i ∈ active) (hlen : (paths i).length ≤ T)
    (hsimple : (paths i).IsPath) (k : ℕ) (hk : 0 < k) (hklen : k ≤ (paths i).length) :
    (capped B (tape active (fun i => (paths i).length) (fun i => (paths i).getVert))
      (start active (fun i => (paths i).getVert)) T).previous ((paths i).getVert k) i =
      some ((paths i).getVert (k-1)) := by
  apply local_pointer B active _ _ T _ i hi hlen hsimple.getVert_injOn k hk hklen
  intro e
  exact (card_le_card (path_edgeUsers_subset active paths e)).trans (hbound e)

theorem path_seen_iff (B : ℕ) (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hbound : ∀ e, (pathUsers active paths e).card ≤ B)
    (i : Token) (hlen : (paths i).length ≤ T) (v : Vertex) :
    i ∈ (capped B (tape active (fun i => (paths i).length) (fun i => (paths i).getVert))
      (start active (fun i => (paths i).getVert)) T).seen v ↔
      i ∈ active ∧ v ∈ (paths i).support := by
  rw [seen_iff B active _ _ T _ i hlen v,← mem_support_iff_getVert]
  intro e
  exact (card_le_card (path_edgeUsers_subset active paths e)).trans (hbound e)

theorem path_firstTime (B : ℕ) (active : Finset Token)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hbound : ∀ e, (pathUsers active paths e).card ≤ B)
    (i : Token) (hi : i ∈ active) (hlen : (paths i).length ≤ T)
    (hsimple : (paths i).IsPath) (k : ℕ) (hk : k ≤ (paths i).length) :
    (capped B (tape active (fun i => (paths i).length) (fun i => (paths i).getVert))
      (start active (fun i => (paths i).getVert)) T).firstTime ((paths i).getVert k) i = some k := by
  apply local_time B active _ _ T _ i hi hlen hsimple.getVert_injOn k hk
  intro e
  exact (card_le_card (path_edgeUsers_subset active paths e)).trans (hbound e)

/-- Keeping any subset of acknowledged paths and reversing them for
finalization cannot increase a physical edge's token load. -/
theorem reverse_pathUsers_subset (active kept : Finset Token) (hkept : kept ⊆ active)
    (paths : ∀ i, G.Walk (source i) (target i)) (e : Sym2 Vertex) :
    pathUsers kept (fun i => (paths i).reverse) e ⊆ pathUsers active paths e := by
  intro i hi
  obtain ⟨hik,hie⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hkept hik, by simpa using hie⟩

/-- The finalization messages for any retained subset reach the blue ends,
using the same capacity and route-length bound as the acknowledgements. -/
theorem finalization_delivered (B : ℕ) (active kept : Finset Token) (hkept : kept ⊆ active)
    (paths : ∀ i, G.Walk (source i) (target i)) (T : ℕ)
    (hbound : ∀ e, (pathUsers active paths e).card ≤ B)
    (i : Token) (hi : i ∈ kept) (hlen : (paths i).length ≤ T) :
    (capped B (tape kept (fun i => (paths i).reverse.length)
      (fun i => (paths i).reverse.getVert))
      (start kept (fun i => (paths i).reverse.getVert)) T).location i = some (source i) := by
  apply paths_delivered B kept (fun i => (paths i).reverse) T _ i hi (by simpa using hlen)
  intro e
  exact (card_le_card (reverse_pathUsers_subset active kept hkept paths e)).trans (hbound e)

end Congest.RouteExecution
