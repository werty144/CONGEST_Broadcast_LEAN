import Congest.PrefixState
import Congest.ReferenceReduction

namespace Congest.TerminalProjection

open scoped BigOperators
universe u v

/-- A root path is lifted to its private start, physical edge atoms, and root. -/
inductive Atom (I : Type u) (V : Type v) where
  | start : I → Atom I V
  | edge : Sym2 V → Atom I V
  | root : Atom I V
  deriving DecidableEq

/-- Concrete graph data interpreting each ordered prefix. Each segment
stops before its endpoint edge, so that only a joining bridge can use
that edge. These fields will be constructed from simple root paths. -/
structure LiftData {V : Type v} [DecidableEq V] (G : SimpleGraph V)
    (I : Type u) [DecidableEq I] (source : V) (T : ℕ) where
  system : PrefixSystem.System I (Atom I V)
  origin : I → V
  origin_ne : ∀ i, origin i ≠ source
  last_root : ∀ i, system.last i = .root
  start_private : ∀ i j, Atom.start j ∈ system.vertices i → j = i
  edge_exclusive : ∀ i j, i ≠ j → origin i = origin j → ∀ e,
    Atom.edge e ∈ system.vertices i → Atom.edge e ∈ system.vertices j → False
  port : I → Atom I V → V
  port_root : ∀ i, port i .root = source
  port_edge : ∀ i e, Atom.edge e ∈ system.vertices i → port i (.edge e) ∈ e
  edge_valid : ∀ i e, Atom.edge e ∈ system.vertices i → e ∈ G.edgeSet
  segment : ∀ i a, a ∈ system.vertices i → G.Walk (origin i) (port i a)
  segment_length : ∀ i a ha, (segment i a ha).length ≤ T
  segment_edges : ∀ i a ha e, e ∈ (segment i a ha).edges →
    Atom.edge e ∈ system.vertices i ∧ system.rank i (.edge e) < system.rank i a

section Joining

variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {a b x y : V}

/-- A bridge along at most one edge. -/
def bridge (h : x = y ∨ G.Adj x y) : G.Walk x y := by
  classical
  exact if heq : x = y then SimpleGraph.Walk.nil.copy rfl heq
    else .cons (h.resolve_left heq) .nil

theorem bridge_length (h : x = y ∨ G.Adj x y) : (bridge h).length ≤ 1 := by
  classical
  unfold bridge
  split_ifs <;> simp

theorem bridge_edges (h : x = y ∨ G.Adj x y) (e : Sym2 V)
    (he : e ∈ (bridge h).edges) : x ≠ y ∧ e = s(x, y) := by
  classical
  unfold bridge at he
  split_ifs at he with hxy
  · simp at he
  · simpa using And.intro hxy he

/-- Join two terminal prefixes at a common edge atom. -/
def join (p : G.Walk a x) (q : G.Walk b y) (h : x = y ∨ G.Adj x y) : G.Walk a b :=
  (p.append (bridge h)).append q.reverse

theorem join_length (p : G.Walk a x) (q : G.Walk b y) (h : x = y ∨ G.Adj x y) :
    (join p q h).length ≤ p.length + q.length + 1 := by
  simp only [join, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  have := bridge_length h
  omega

theorem join_edges (p : G.Walk a x) (q : G.Walk b y) (h : x = y ∨ G.Adj x y)
    (e : Sym2 V) (he : e ∈ (join p q h).edges) :
    e ∈ p.edges ∨ e ∈ q.edges ∨ (x ≠ y ∧ e = s(x, y)) := by
  simp only [join, SimpleGraph.Walk.edges_append, List.mem_append,
    SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
  rcases he with (hp | hb) | hq
  · exact Or.inl hp
  · exact Or.inr (Or.inr (bridge_edges h e hb))
  · exact Or.inr (Or.inl hq)

theorem same_or_adj_of_edge {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hx : x ∈ e) (hy : y ∈ e) : x = y ∨ G.Adj x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · have heq := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
    rw [heq] at he
    exact Or.inr he

end Joining
end Congest.TerminalProjection
