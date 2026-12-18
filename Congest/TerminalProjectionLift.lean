import Congest.TerminalProjectionDefs

/-! The edge-vertex lift is constructed from concrete root walks. -/
namespace Congest.TerminalProjection

universe u v
variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {I : Type u} [DecidableEq I] {source : V} {T : ℕ}

private theorem walk_take_edges {a b : V} (w : G.Walk a b) (n : ℕ) :
    (w.take n).edges = w.edges.take n := by
  induction w generalizing n with
  | nil => simp [SimpleGraph.Walk.take]
  | cons h w ih => cases n <;> simp [SimpleGraph.Walk.take, ih]

private theorem walk_edge_get {a b : V} (w : G.Walk a b) (n : ℕ) (hn : n < w.length) :
    w.edges[n]'(by simpa using hn) = s(w.getVert n, w.getVert (n + 1)) := by
  induction w generalizing n with
  | nil => simp at hn
  | cons h w ih =>
    cases n with
    | zero => simp [SimpleGraph.Walk.getVert]
    | succ n => simpa [SimpleGraph.Walk.getVert] using ih n (by simpa using hn)

private theorem idxOf_lt_of_mem_take {α : Type*} [DecidableEq α]
    {l : List α} {x : α} {n : ℕ} (hx : x ∈ l.take n) : l.idxOf x < n := by
  have hi : (l.take n).idxOf x < (l.take n).length := List.idxOf_lt_length_iff.mpr hx
  have heq : l.idxOf x = (l.take n).idxOf x := by
    conv_lhs => rw [← List.take_append_drop n l]
    exact List.idxOf_append_of_mem hx
  rw [heq]
  exact hi.trans_le (List.length_take_le _ _)

namespace RootWalks

variable (origin : I → V) (walk : ∀ i, G.Walk (origin i) source)

def vertices (i : I) : Finset (Atom I V) :=
  insert (.start i) (insert .root ((walk i).edges.toFinset.image Atom.edge))

def rank (i : I) : Atom I V → ℕ
  | .start _ => 0
  | .edge e => (walk i).edges.idxOf e + 1
  | .root => (walk i).length + 1

@[simp] theorem start_mem (i j : I) :
    Atom.start j ∈ vertices origin walk i ↔ j = i := by
  simp [vertices]

@[simp] theorem edge_mem (i : I) (e : Sym2 V) :
    Atom.edge e ∈ vertices origin walk i ↔ e ∈ (walk i).edges := by
  simp [vertices]

@[simp] theorem root_mem (i : I) : Atom.root ∈ vertices origin walk i := by
  simp [vertices]

theorem rank_injective (i : I) : Set.InjOn (rank origin walk i) (vertices origin walk i : Set _) := by
  intro a ha b hb heq
  cases a with
  | start j =>
    have hji : j = i := (start_mem origin walk i j).mp ha
    cases b with
    | start k =>
      have hki : k = i := (start_mem origin walk i k).mp hb
      simp [hji, hki]
    | edge e => simp [rank] at heq
    | root => simp [rank] at heq
  | edge e =>
    have he : e ∈ (walk i).edges := (edge_mem origin walk i e).mp ha
    have hlt : (walk i).edges.idxOf e < (walk i).length := by
      simpa using List.idxOf_lt_length_iff.mpr he
    cases b with
    | start k => simp [rank] at heq
    | edge f =>
      have hf : f ∈ (walk i).edges := (edge_mem origin walk i f).mp hb
      have hi : (walk i).edges.idxOf e = (walk i).edges.idxOf f := by
        simpa [rank] using heq
      exact congrArg Atom.edge ((List.idxOf_inj he hf).mp hi)
    | root => simp [rank] at heq; omega
  | root =>
    cases b with
    | start k => simp [rank] at heq
    | edge e =>
      have he : e ∈ (walk i).edges := (edge_mem origin walk i e).mp hb
      have hlt : (walk i).edges.idxOf e < (walk i).length := by
        simpa using List.idxOf_lt_length_iff.mpr he
      simp [rank] at heq
      omega
    | root => rfl

def system : PrefixSystem.System I (Atom I V) where
  vertices := vertices origin walk
  rank := rank origin walk
  rank_injective := rank_injective origin walk
  first := Atom.start
  first_mem i := by simp
  first_rank _ := rfl
  first_private i j hij hmem := hij ((start_mem origin walk j i).mp hmem)
  last _ := .root
  last_mem i := root_mem origin walk i
  rank_le_last i a ha := by
    cases a with
    | start _ => simp [rank]
    | edge e =>
      have he := (edge_mem origin walk i e).mp ha
      have hlt : (walk i).edges.idxOf e < (walk i).length := by
        simpa using List.idxOf_lt_length_iff.mpr he
      simp only [rank]
      omega
    | root => exact le_rfl

def port (i : I) : Atom I V → V
  | .start _ => origin i
  | .edge e => (walk i).getVert ((walk i).edges.idxOf e)
  | .root => source

def segment (i : I) (a : Atom I V) : G.Walk (origin i) (port origin walk i a) :=
  match a with
  | .start _ => .nil
  | .edge e => (walk i).take ((walk i).edges.idxOf e)
  | .root => walk i

theorem segment_length (hlen : ∀ i, (walk i).length ≤ T) (i : I) (a : Atom I V) :
    (segment origin walk i a).length ≤ T := by
  cases a with
  | start _ => simp [segment]
  | edge e =>
    simp only [segment, SimpleGraph.Walk.take_length]
    exact (min_le_right _ _).trans (hlen i)
  | root => exact hlen i

theorem segment_edges (i : I) (a : Atom I V) (e : Sym2 V)
    (he : e ∈ (segment origin walk i a).edges) :
    Atom.edge e ∈ vertices origin walk i ∧
      rank origin walk i (.edge e) < rank origin walk i a := by
  cases a with
  | start _ => simp [segment] at he
  | edge f =>
    change e ∈ ((walk i).take ((walk i).edges.idxOf f)).edges at he
    rw [walk_take_edges] at he
    have hm := List.mem_of_mem_take he
    have hi := idxOf_lt_of_mem_take he
    exact ⟨(edge_mem origin walk i e).mpr hm, Nat.add_lt_add_right hi 1⟩
  | root =>
    change e ∈ (walk i).edges at he
    have hi : (walk i).edges.idxOf e < (walk i).length := by
      simpa using List.idxOf_lt_length_iff.mpr he
    exact ⟨(edge_mem origin walk i e).mpr he, Nat.add_lt_add_right hi 1⟩

theorem port_edge (i : I) (e : Sym2 V) (he : Atom.edge e ∈ vertices origin walk i) :
    port origin walk i (.edge e) ∈ e := by
  have hm := (edge_mem origin walk i e).mp he
  have hn : (walk i).edges.idxOf e < (walk i).length := by
    simpa using List.idxOf_lt_length_iff.mpr hm
  have hget := walk_edge_get (walk i) ((walk i).edges.idxOf e) hn
  rw [List.getElem_idxOf] at hget
  have hh := Sym2.mem_mk_left ((walk i).getVert ((walk i).edges.idxOf e))
    ((walk i).getVert ((walk i).edges.idxOf e+1))
  rw [← hget] at hh
  exact hh

/-- Every root-walk family with edge-disjoint copies of each terminal
produces the concrete interpretation used by prefix projection. -/
def lift (hne : ∀ i, origin i ≠ source)
    (hlen : ∀ i, (walk i).length ≤ T)
    (hdisjoint : ∀ i j, i ≠ j → origin i = origin j → ∀ e,
      e ∈ (walk i).edges → e ∈ (walk j).edges → False) : LiftData G I source T where
  system := system origin walk
  origin := origin
  origin_ne := hne
  last_root _ := rfl
  start_private i j hj := (start_mem origin walk i j).mp hj
  edge_exclusive i j hij horigin e hi hj :=
    hdisjoint i j hij horigin e ((edge_mem origin walk i e).mp hi)
      ((edge_mem origin walk j e).mp hj)
  port := port origin walk
  port_root _ := rfl
  port_edge := port_edge origin walk
  edge_valid i e he := (walk i).edges_subset_edgeSet ((edge_mem origin walk i e).mp he)
  segment i a _ := segment origin walk i a
  segment_length i a _ := segment_length origin walk hlen i a
  segment_edges i a _ e he := segment_edges origin walk i a e he

end RootWalks
end Congest.TerminalProjection
