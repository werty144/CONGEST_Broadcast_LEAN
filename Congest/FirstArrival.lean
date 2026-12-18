import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# First-arrival predecessor paths

The predecessor stored on the first visit has a strictly smaller first-visit
time. Following these immutable pointers therefore produces a simple path
back to the token's origin in at most the number of walk steps. This is the
loop-erasure argument in Lemma A.3, using actual `SimpleGraph.Walk` objects.

The input here is a successful token's full walk. Proving that the distributed
message buffers preserve exactly these first-arrival pointers is a separate
operational obligation.
-/

namespace Congest.FirstArrival

variable {Vertex : Type*} {G : SimpleGraph Vertex}

/-- Every step of this walk follows the specified predecessor function. -/
inductive Follows (pred : Vertex → Vertex) : {u v : Vertex} → G.Walk u v → Prop
  | nil (u : Vertex) : Follows pred (.nil : G.Walk u u)
  | cons {u v w : Vertex} {h : G.Adj u v} {p : G.Walk v w}
      (hpred : pred u = v) (htail : Follows pred p) : Follows pred (.cons h p)

/-- An extracted predecessor path cannot acquire an edge that was absent
from the underlying predecessor records. -/
theorem Follows.edges_allowed
    {pred : Vertex → Vertex} (source : Vertex) (visited : Set Vertex)
    (allowed : Set (Sym2 Vertex)) (hsource : pred source = source)
    (hnext : ∀ v ∈ visited, v ≠ source → s(v, pred v) ∈ allowed)
    {u v : Vertex} {p : G.Walk u v} (hf : Follows pred p)
    (hsupport : ∀ w ∈ p.support, w ∈ visited) :
    ∀ e ∈ p.edges, e ∈ allowed := by
  induction hf with
  | nil u => simp
  | @cons u v w hadj p hp hf ih =>
      intro e he
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · have hne : u ≠ source := by
          intro hu
          have hv : v = source := by rw [← hp, hu, hsource]
          exact hadj.ne (hu.trans hv.symm)
        have hu : u ∈ visited := hsupport u (by simp)
        simpa only [hp] using hnext u hu hne
      · apply ih ?_ e he
        intro x hx
        exact hsupport x (by simpa using Or.inr hx)

/-- A strictly decreasing natural rank on predecessor edges gives a simple
path, with a length bound, from every visited vertex to the root. -/
theorem ranked_predecessor_path
    (source : Vertex) (visited : Set Vertex) (rank : Vertex → ℕ) (pred : Vertex → Vertex)
    (hnext : ∀ v ∈ visited, v ≠ source →
      pred v ∈ visited ∧ G.Adj v (pred v) ∧ rank (pred v) < rank v)
    (v : Vertex) (hv : v ∈ visited) :
    ∃ p : G.Walk v source, p.IsPath ∧ p.length ≤ rank v ∧
      (∀ u ∈ p.support, u ∈ visited ∧ rank u ≤ rank v) ∧ Follows pred p := by
  classical
  have aux : ∀ m, ∀ v, v ∈ visited → rank v = m →
      ∃ p : G.Walk v source, p.IsPath ∧ p.length ≤ rank v ∧
        (∀ u ∈ p.support, u ∈ visited ∧ rank u ≤ rank v) ∧ Follows pred p := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro v hv hrv
        by_cases hvs : v = source
        · subst v
          refine ⟨.nil, .nil, Nat.zero_le _, ?_, .nil source⟩
          intro u hu
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
          subst u
          exact ⟨hv, le_rfl⟩
        · obtain ⟨hpv, hadj, hrank⟩ := hnext v hv hvs
          obtain ⟨p, hpath, hlen, hsupport, hfollow⟩ :=
            ih (rank (pred v)) (by omega) (pred v) hpv rfl
          refine ⟨.cons hadj p, hpath.cons ?_, ?_, ?_, .cons rfl hfollow⟩
          · intro hmem
            have hh := (hsupport v hmem).2
            omega
          · simp only [SimpleGraph.Walk.length_cons]
            omega
          · intro u hu
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ⟨hv, le_rfl⟩
            · exact ⟨(hsupport u hu).1, (hsupport u hu).2.trans (Nat.le_of_lt hrank)⟩
  exact aux (rank v) v hv rfl

/-- Vertices reached by the walk, including its starting position. -/
def Visited (trace : ℕ → Vertex) (length : ℕ) : Set Vertex :=
  {v | ∃ t, t ≤ length ∧ trace t = v}

/-- Undirected edges crossed by at least one step of the original walk. -/
def Traversed (trace : ℕ → Vertex) (length : ℕ) : Set (Sym2 Vertex) :=
  {e | ∃ t, t < length ∧ s(trace t, trace (t + 1)) = e}

/-- First visit time, with a harmless default for vertices outside the trace.
Only visited vertices are used below. -/
noncomputable def firstVisit (trace : ℕ → Vertex) (length : ℕ) (v : Vertex) : ℕ := by
  classical
  exact if hv : v ∈ Visited trace length then Nat.find hv else 0

theorem firstVisit_spec {trace : ℕ → Vertex} {length : ℕ} {v : Vertex}
    (hv : v ∈ Visited trace length) :
    firstVisit trace length v ≤ length ∧ trace (firstVisit trace length v) = v := by
  classical
  simpa only [firstVisit, dif_pos hv] using Nat.find_spec hv

theorem firstVisit_le_of_visit {trace : ℕ → Vertex} {length t : ℕ} {v : Vertex}
    (ht : t ≤ length) (heq : trace t = v) : firstVisit trace length v ≤ t := by
  classical
  have hv : v ∈ Visited trace length := ⟨t, ht, heq⟩
  simpa only [firstVisit, dif_pos hv] using Nat.find_min' hv ⟨ht, heq⟩

@[simp] theorem firstVisit_source (trace : ℕ → Vertex) (length : ℕ) :
    firstVisit trace length (trace 0) = 0 :=
  Nat.eq_zero_of_le_zero (firstVisit_le_of_visit (Nat.zero_le length) rfl)

theorem firstVisit_pos {trace : ℕ → Vertex} {length : ℕ} {v : Vertex}
    (hv : v ∈ Visited trace length) (hne : v ≠ trace 0) :
    0 < firstVisit trace length v := by
  have heq := (firstVisit_spec hv).2
  by_contra h
  have hz : firstVisit trace length v = 0 := Nat.eq_zero_of_not_pos h
  exact hne (by simpa only [hz] using heq.symm)

/-- The vertex immediately preceding the first visit. The source maps to
itself; it never forwards an acknowledgement further. -/
noncomputable def predecessor (trace : ℕ → Vertex) (length : ℕ) (v : Vertex) : Vertex :=
  trace (firstVisit trace length v - 1)

@[simp] theorem predecessor_source (trace : ℕ → Vertex) (length : ℕ) :
    predecessor trace length (trace 0) = trace 0 := by
  simp [predecessor]

theorem predecessor_visited {trace : ℕ → Vertex} {length : ℕ} {v : Vertex}
    (hv : v ∈ Visited trace length) :
    predecessor trace length v ∈ Visited trace length := by
  have ht := (firstVisit_spec hv).1
  exact ⟨firstVisit trace length v - 1, by omega, rfl⟩

theorem predecessor_rank_lt {trace : ℕ → Vertex} {length : ℕ} {v : Vertex}
    (hv : v ∈ Visited trace length) (hne : v ≠ trace 0) :
    firstVisit trace length (predecessor trace length v) < firstVisit trace length v := by
  have ht := (firstVisit_spec hv).1
  have hp := firstVisit_pos hv hne
  have hl : firstVisit trace length (predecessor trace length v) ≤
      firstVisit trace length v - 1 :=
    firstVisit_le_of_visit (by omega) rfl
  omega

theorem predecessor_adj {trace : ℕ → Vertex} {length : ℕ}
    (hwalk : ∀ t < length, G.Adj (trace t) (trace (t + 1))) {v : Vertex}
    (hv : v ∈ Visited trace length) (hne : v ≠ trace 0) :
    G.Adj v (predecessor trace length v) := by
  have ht := (firstVisit_spec hv).1
  have heq := (firstVisit_spec hv).2
  have hp := firstVisit_pos hv hne
  have hadj := (hwalk (firstVisit trace length v - 1) (by omega)).symm
  simpa only [Nat.sub_add_cancel hp, heq, predecessor] using hadj

theorem predecessor_edge_traversed {trace : ℕ → Vertex} {length : ℕ} {v : Vertex}
    (hv : v ∈ Visited trace length) (hne : v ≠ trace 0) :
    s(v, predecessor trace length v) ∈ Traversed trace length := by
  have ht := (firstVisit_spec hv).1
  have heq := (firstVisit_spec hv).2
  have hp := firstVisit_pos hv hne
  refine ⟨firstVisit trace length v - 1, by omega, ?_⟩
  simp only [Nat.sub_add_cancel hp, heq, predecessor]
  exact Sym2.eq_swap

/-- The immutable first-arrival pointers of any finite graph walk yield a
simple graph path to its origin, without increasing the length. -/
theorem first_arrival_path (trace : ℕ → Vertex) (length : ℕ)
    (hwalk : ∀ t < length, G.Adj (trace t) (trace (t + 1)))
    (v : Vertex) (hv : v ∈ Visited trace length) :
    ∃ p : G.Walk v (trace 0), p.IsPath ∧ p.length ≤ length ∧
      (∀ u ∈ p.support, u ∈ Visited trace length) ∧ Follows (predecessor trace length) p := by
  have hn : ∀ u ∈ Visited trace length, u ≠ trace 0 →
      predecessor trace length u ∈ Visited trace length ∧
      G.Adj u (predecessor trace length u) ∧
      firstVisit trace length (predecessor trace length u) < firstVisit trace length u := by
    intro u hu hne
    exact ⟨predecessor_visited hu, predecessor_adj hwalk hu hne, predecessor_rank_lt hu hne⟩
  obtain ⟨p, hp, hlen, hsupport, hfollow⟩ := ranked_predecessor_path (trace 0)
    (Visited trace length) (firstVisit trace length) (predecessor trace length) hn v hv
  exact ⟨p, hp, hlen.trans (firstVisit_spec hv).1, fun u hu => (hsupport u hu).1, hfollow⟩

/-- The path installed from first-arrival pointers is simple, short, and
uses only edges traversed by that token. The last property is what allows
walk traffic to bound installed path congestion. -/
theorem first_arrival_path_with_edges (trace : ℕ → Vertex) (length : ℕ)
    (hwalk : ∀ t < length, G.Adj (trace t) (trace (t + 1)))
    (v : Vertex) (hv : v ∈ Visited trace length) :
    ∃ p : G.Walk v (trace 0), p.IsPath ∧ p.length ≤ length ∧
      Follows (predecessor trace length) p ∧
      (∀ e ∈ p.edges, e ∈ Traversed trace length) := by
  obtain ⟨p, hp, hlen, hsupport, hfollow⟩ := first_arrival_path trace length hwalk v hv
  refine ⟨p, hp, hlen, hfollow, ?_⟩
  exact hfollow.edges_allowed (trace 0) (Visited trace length) (Traversed trace length)
    (predecessor_source trace length)
    (fun _ hu hne => predecessor_edge_traversed hu hne) hsupport

end Congest.FirstArrival
