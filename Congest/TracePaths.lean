import Congest.Sampling
import Congest.FirstArrival

/-!
# From successful token trajectories to installed graph paths

A positive-probability labelled token trajectory has a physical graph-walk
prefix ending at its first blue vertex. Immutable first-arrival predecessors
extract a simple path using only edges crossed by that same token.
-/

namespace Congest.TracePaths

open Sampling
open Sampling.Flow.Exits

noncomputable section
attribute [local instance] Classical.propDecidable

variable {A B Vertex : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {F : Sampling.Flow A} (L : F.Exits B)

/-- Extend a finite trajectory by its final state. -/
def stateAt {S : Type*} {T : ℕ} (trace : Fin (T + 1) → S) (t : ℕ) : S :=
  trace ⟨min t T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem at_le {S : Type*} {T : ℕ} (trace : Fin (T + 1) → S) {t : ℕ} (ht : t ≤ T) :
    stateAt trace t = trace ⟨t, Nat.lt_succ_of_le ht⟩ := by
  simp [stateAt, Nat.min_eq_left ht]

@[simp] theorem at_last {S : Type*} {T : ℕ} (trace : Fin (T + 1) → S) :
    stateAt trace T = trace (Fin.last T) := by simp [stateAt, Fin.last]

theorem positive_at_step (μ : Distribution (State A B)) (T : ℕ)
    (trace : Fin (T + 1) → State A B) (htrace : 0 < (L.traces μ T).weight trace)
    (t : ℕ) (ht : t < T) : 0 < (L.kernel t (stateAt trace t)).weight (stateAt trace (t + 1)) := by
  have hp := μ.positive_trajectory_transition L.kernel T trace htrace ⟨t, ht⟩
  simpa [stateAt, Nat.min_eq_left (Nat.le_of_lt ht), Nat.min_eq_left (Nat.succ_le_of_lt ht)] using hp

theorem terminal_step_eq (t : ℕ) (b : Option B) (next : State A B)
    (hp : 0 < (L.kernel t (.inr b)).weight next) : next = .inr b := by
  by_contra h
  simp [Sampling.Flow.Exits.kernel, Distribution.pure_weight, h] at hp

theorem terminal_persists (trace : ℕ → State A B) (T t s : ℕ)
    (hstep : ∀ i < T, 0 < (L.kernel i (trace i)).weight (trace (i + 1)))
    (hts : t ≤ s) (hs : s ≤ T) (b : Option B) (hstart : trace t = .inr b) :
    trace s = .inr b := by
  revert hs
  induction s, hts using Nat.le_induction with
  | base => intro _; exact hstart
  | succ s hts ih =>
      intro hs
      have hprev := ih (by omega)
      have hp := hstep s (by omega)
      rw [hprev] at hp
      exact terminal_step_eq L s b (trace (s + 1)) hp

/-- A successful positive-probability trajectory starts at its actual origin
and stays active until the first occurrence of its blue endpoint. -/
theorem successful_prefix (origin : A) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (T : ℕ) (trace : Fin (T + 1) → State A B) (finish : B)
    (htrace : 0 < (L.traces (initialToken origin p hp hp') T).weight trace)
    (hfinish : trace (Fin.last T) = .inr (some finish)) :
    ∃ length : ℕ, length ≤ T ∧ stateAt trace 0 = .inl origin ∧
      stateAt trace length = .inr (some finish) ∧
      (∀ t < length, ∃ u : A, stateAt trace t = .inl u) := by
  let μ : Distribution (State A B) := initialToken origin p hp hp'
  have hstep : ∀ t < T, 0 < (L.kernel t (stateAt trace t)).weight (stateAt trace (t + 1)) :=
    positive_at_step L μ T trace htrace
  have hfinal : stateAt trace T = .inr (some finish) := by simpa using hfinish
  have hi : 0 < μ.weight (stateAt trace 0) := by
    have h := μ.positive_trajectory_state L.kernel T trace htrace (0 : Fin (T + 1))
    simpa [stateAt, Distribution.evolve] using h
  have hstart : stateAt trace 0 = .inl origin := by
    cases hzero : stateAt trace 0 with
    | inl u =>
        have hu : u = origin := by
          by_contra hne
          simp [μ, initialToken, hzero, hne] at hi
        exact congrArg Sum.inl hu
    | inr ob =>
        cases ob with
        | none =>
            have hend := terminal_persists L (stateAt trace) T 0 T hstep (by omega) le_rfl none hzero
            have heq := hfinal.symm.trans hend
            simp at heq
        | some b => simp [μ, initialToken, hzero] at hi
  have hex : ∃ t : ℕ, t ≤ T ∧ stateAt trace t = .inr (some finish) := ⟨T, le_rfl, hfinal⟩
  let length := Nat.find hex
  have hlength : length ≤ T ∧ stateAt trace length = .inr (some finish) := Nat.find_spec hex
  refine ⟨length, hlength.1, hstart, hlength.2, ?_⟩
  intro t ht
  cases hstate : stateAt trace t with
  | inl u => exact ⟨u, rfl⟩
  | inr ob =>
      have hend := terminal_persists L (stateAt trace) T t T hstep (by omega) le_rfl ob hstate
      have hob : ob = some finish := Sum.inr.inj (hend.symm.trans hfinal)
      have hfirst : length ≤ t := Nat.find_min' hex ⟨by omega, by simpa [hob] using hstate⟩
      omega

def project (activeVertex : A → Vertex) (blueVertex : B → Vertex) (fallback : Vertex) :
    State A B → Vertex
  | .inl u => activeVertex u
  | .inr none => fallback
  | .inr (some b) => blueVertex b

def labelVertex (activeVertex : A → Vertex) (blueVertex : B → Vertex) : A ⊕ B → Vertex
  | .inl u => activeVertex u
  | .inr b => blueVertex b

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
@[simp] theorem project_vertex (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (fallback : Vertex) (v : A ⊕ B) :
    project activeVertex blueVertex fallback (vertex v) = labelVertex activeVertex blueVertex v := by
  cases v <;> rfl

/-- Its first entry is definitionally the origin, so the resulting graph walk
has that exact endpoint type without any transport of dependent proofs. -/
def vertexTrace (activeVertex : A → Vertex) (blueVertex : B → Vertex) (origin : A)
    {T : ℕ} (trace : Fin (T + 1) → State A B) : ℕ → Vertex
  | 0 => activeVertex origin
  | t + 1 => project activeVertex blueVertex (activeVertex origin) (stateAt trace (t + 1))

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem vertexTrace_eq_project (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (origin : A) {T : ℕ} (trace : Fin (T + 1) → State A B)
    (hstart : stateAt trace 0 = .inl origin) (t : ℕ) :
    vertexTrace activeVertex blueVertex origin trace t =
      project activeVertex blueVertex (activeVertex origin) (stateAt trace t) := by
  cases t with
  | zero => simp [vertexTrace, hstart, project]
  | succ t => rfl

/-- A successful trajectory yields an actual simple graph path from its blue
endpoint to its red origin. Every installed path edge is a transition of that
same token, with the original active/blue labels retained in the witness. -/
theorem successful_trace_path_full (G : SimpleGraph Vertex)
    (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hphysical : ∀ t (u : A) (v : A ⊕ B),
      0 < (L.kernel t (.inl u)).weight (vertex v) →
        G.Adj (activeVertex u) (labelVertex activeVertex blueVertex v))
    (origin : A) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (T : ℕ) (trace : Fin (T + 1) → State A B) (finish : B)
    (htrace : 0 < (L.traces (initialToken origin p hp hp') T).weight trace)
    (hfinish : trace (Fin.last T) = .inr (some finish)) :
    ∃ length : ℕ, length ≤ T ∧ ∃ path : G.Walk (blueVertex finish) (activeVertex origin),
      path.IsPath ∧ path.length ≤ T ∧
      FirstArrival.Follows
        (FirstArrival.predecessor (vertexTrace activeVertex blueVertex origin trace) length) path ∧
      (∀ e ∈ path.edges, ∃ t : Fin T, ∃ u : A, ∃ v : A ⊕ B,
        trace t.castSucc = .inl u ∧ trace t.succ = vertex v ∧
          s(activeVertex u, labelVertex activeVertex blueVertex v) = e) ∧
      stateAt trace 0 = .inl origin ∧
      stateAt trace length = .inr (some finish) ∧
      (∀ t < length, ∃ u : A, stateAt trace t = .inl u) ∧
      (∀ u ∈ path.support,
        u ∈ FirstArrival.Visited (vertexTrace activeVertex blueVertex origin trace) length) := by
  obtain ⟨length, hlen, hstart, hblue, hactive⟩ :=
    successful_prefix L origin p hp hp' T trace finish htrace hfinish
  let w := vertexTrace activeVertex blueVertex origin trace
  have htransition (t : ℕ) (ht : t < length) :
      ∃ u : A, ∃ v : A ⊕ B,
        stateAt trace t = .inl u ∧ stateAt trace (t + 1) = vertex v ∧
          G.Adj (activeVertex u) (labelVertex activeVertex blueVertex v) := by
    obtain ⟨u, hu⟩ := hactive t ht
    have hpos := positive_at_step L (initialToken origin p hp hp') T trace htrace t (by omega)
    rw [hu] at hpos
    by_cases hlast : t + 1 = length
    · have hv : stateAt trace (t + 1) = .inr (some finish) := by rw [hlast]; exact hblue
      rw [hv] at hpos
      exact ⟨u, .inr finish, hu, hv, hphysical t u (.inr finish) hpos⟩
    · obtain ⟨v, hv⟩ := hactive (t + 1) (by omega)
      rw [hv] at hpos
      exact ⟨u, .inl v, hu, hv, hphysical t u (.inl v) hpos⟩
  have hwalk : ∀ t < length, G.Adj (w t) (w (t + 1)) := by
    intro t ht
    obtain ⟨u, v, hu, hv, hadj⟩ := htransition t ht
    dsimp only [w]
    rw [vertexTrace_eq_project activeVertex blueVertex origin trace hstart t,
      vertexTrace_eq_project activeVertex blueVertex origin trace hstart (t + 1), hu, hv]
    rw [project_vertex]
    exact hadj
  have hvisited : blueVertex finish ∈ FirstArrival.Visited w length := by
    refine ⟨length, le_rfl, ?_⟩
    dsimp only [w]
    rw [vertexTrace_eq_project activeVertex blueVertex origin trace hstart length, hblue]
    rfl
  obtain ⟨path, hpath, hpathlen, hsupport, hfollow⟩ :=
    FirstArrival.first_arrival_path w length hwalk (blueVertex finish) hvisited
  have hedges : ∀ e ∈ path.edges, e ∈ FirstArrival.Traversed w length :=
    hfollow.edges_allowed (w 0) (FirstArrival.Visited w length) (FirstArrival.Traversed w length)
      (FirstArrival.predecessor_source w length)
      (fun _ hu hne => FirstArrival.predecessor_edge_traversed hu hne) hsupport
  refine ⟨length, hlen, path, hpath, hpathlen.trans hlen, hfollow, ?_,
    hstart,hblue,hactive,hsupport⟩
  intro e he
  obtain ⟨t, ht, hEdge⟩ := hedges e he
  obtain ⟨u, v, hu, hv, _hadj⟩ := htransition t ht
  have htT : t < T := ht.trans_le hlen
  refine ⟨⟨t, htT⟩, u, v, ?_, ?_, ?_⟩
  · simpa [stateAt, Nat.min_eq_left (Nat.le_of_lt htT)] using hu
  · simpa [stateAt, Nat.min_eq_left (Nat.succ_le_of_lt htT)] using hv
  · dsimp only [w] at hEdge
    rw [vertexTrace_eq_project activeVertex blueVertex origin trace hstart t,
      vertexTrace_eq_project activeVertex blueVertex origin trace hstart (t + 1), hu, hv] at hEdge
    rw [project_vertex] at hEdge
    exact hEdge

/-- The original compact path interface, obtained from the full trajectory
and support theorem above. -/
theorem successful_trace_path (G : SimpleGraph Vertex)
    (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hphysical : ∀ t (u : A) (v : A ⊕ B),
      0 < (L.kernel t (.inl u)).weight (vertex v) →
        G.Adj (activeVertex u) (labelVertex activeVertex blueVertex v))
    (origin : A) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (T : ℕ) (trace : Fin (T + 1) → State A B) (finish : B)
    (htrace : 0 < (L.traces (initialToken origin p hp hp') T).weight trace)
    (hfinish : trace (Fin.last T) = .inr (some finish)) :
    ∃ length : ℕ, length ≤ T ∧ ∃ path : G.Walk (blueVertex finish) (activeVertex origin),
      path.IsPath ∧ path.length ≤ T ∧
      FirstArrival.Follows
        (FirstArrival.predecessor (vertexTrace activeVertex blueVertex origin trace) length) path ∧
      (∀ e ∈ path.edges, ∃ t : Fin T, ∃ u : A, ∃ v : A ⊕ B,
        trace t.castSucc = .inl u ∧ trace t.succ = vertex v ∧
          s(activeVertex u, labelVertex activeVertex blueVertex v) = e) := by
  obtain ⟨length,hlen,path,hpath,hplen,hfollow,hedges,_⟩ :=
    successful_trace_path_full L G activeVertex blueVertex hphysical origin p hp hp'
      T trace finish htrace hfinish
  exact ⟨length,hlen,path,hpath,hplen,hfollow,hedges⟩

omit [Fintype A] [Fintype B] in
/-- When active and blue labels form a genuine partition of graph vertices,
an extracted physical edge implies the same token's edge-use event appearing
in the congestion estimate. -/
theorem provenance_implies_edge_use (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (T : ℕ) (trace : Fin (T + 1) → State A B) (a b : A ⊕ B)
    (hprovenance : ∃ t : Fin T, ∃ u : A, ∃ v : A ⊕ B,
      trace t.castSucc = .inl u ∧ trace t.succ = vertex v ∧
        s(activeVertex u, labelVertex activeVertex blueVertex v) =
          s(labelVertex activeVertex blueVertex a, labelVertex activeVertex blueVertex b)) :
    usesEdge T a b trace = true := by
  obtain ⟨t, u, v, hu, hv, heq⟩ := hprovenance
  change s(labelVertex activeVertex blueVertex (.inl u), labelVertex activeVertex blueVertex v) =
    s(labelVertex activeVertex blueVertex a, labelVertex activeVertex blueVertex b) at heq
  unfold usesEdge
  apply decide_eq_true_eq.mpr
  rcases Sym2.eq_iff.mp heq with heq | heq
  · have hua : (.inl u : A ⊕ B) = a := hinjective heq.1
    have hvb : v = b := hinjective heq.2
    refine ⟨t, Or.inl ⟨?_, ?_⟩⟩
    · rw [← hua]
      exact hu
    · simpa only [hvb] using hv
  · have hub : (.inl u : A ⊕ B) = b := hinjective heq.1
    have hva : v = a := hinjective heq.2
    refine ⟨t, Or.inr ⟨?_, ?_⟩⟩
    · rw [← hub]
      exact hu
    · simpa only [hva] using hv

/-- Retaining one path per successful token cannot increase edge congestion.
The edge lists may be those of the paths constructed above, with empty lists
for discarded tokens. -/
theorem installed_edge_users_le [DecidableEq Vertex]
    {I : Type*} [Fintype I] [DecidableEq I]
    (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (T : ℕ) (trace : I → Fin (T + 1) → State A B) (edges : I → List (Sym2 Vertex))
    (hprovenance : ∀ i e, e ∈ edges i → ∃ t : Fin T, ∃ u : A, ∃ v : A ⊕ B,
      trace i t.castSucc = .inl u ∧ trace i t.succ = vertex v ∧
        s(activeVertex u, labelVertex activeVertex blueVertex v) = e)
    (a b : A ⊕ B) :
    (Finset.univ.filter fun i =>
      s(labelVertex activeVertex blueVertex a, labelVertex activeVertex blueVertex b) ∈ edges i).card ≤
      (Finset.univ.filter fun i => usesEdge T a b (trace i) = true).card := by
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  exact provenance_implies_edge_use activeVertex blueVertex hinjective T (trace i) a b
    (hprovenance i _ (Finset.mem_filter.mp hi).2)

end
end Congest.TracePaths
