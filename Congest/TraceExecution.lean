import Congest.RouteExecution
import Congest.FlowBridge

/-!
# Labelled trajectories are the concrete local execution tapes

The finite probability space used by the sampling proof contains a complete
random-choice tape for each token. On its support, blue/dead states are
absorbing and every requested move is a physical graph edge. This file turns
those outcomes into the concrete capped queue protocol, and identifies its
edge-user counts with the indicators in the Chernoff bound.
-/

noncomputable section

namespace Congest.TraceExecution

open Sampling Sampling.Flow.Exits TracePaths
open Finset

variable {A B Vertex Token : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype Vertex] [DecidableEq Vertex]
  [Fintype Token] [LinearOrder Token]
variable {F : Sampling.Flow A} (L : F.Exits B)

def physicalState (activeVertex : A → Vertex) (blueVertex : B → Vertex) :
    Flow.Exits.State A B → Option Vertex
  | .inl u => some (activeVertex u)
  | .inr none => none
  | .inr (some b) => some (blueVertex b)

def move (activeVertex : A → Vertex) (blueVertex : B → Vertex) :
    Flow.Exits.State A B → Flow.Exits.State A B → Option (Vertex × Vertex)
  | .inl u, .inl v => some (activeVertex u,activeVertex v)
  | .inl u, .inr (some b) => some (activeVertex u,blueVertex b)
  | _, _ => none

@[simp] theorem move_vertex (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (u : A) (v : A ⊕ B) :
    move activeVertex blueVertex (.inl u) (vertex v) =
      some (activeVertex u,labelVertex activeVertex blueVertex v) := by
  cases v <;> rfl

theorem move_some (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (x y : Flow.Exits.State A B) (d : Vertex × Vertex)
    (hmove : move activeVertex blueVertex x y = some d) :
    ∃ u : A, ∃ v : A ⊕ B, x = .inl u ∧ y = vertex v ∧
      (activeVertex u,labelVertex activeVertex blueVertex v) = d := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact ⟨u,.inl v,rfl,rfl,Option.some.inj hmove⟩
    | inr b =>
      cases b with
      | none => simp [move] at hmove
      | some b => exact ⟨u,.inr b,rfl,rfl,Option.some.inj hmove⟩
  | inr b => cases y <;> simp [move] at hmove

def tape (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    {T : ℕ} (trace : Token → Fin (T+1) → Flow.Exits.State A B) :
    WalkExecution.Tape Token Vertex := fun t i =>
  if t < T then move activeVertex blueVertex (stateAt (trace i) t)
    (stateAt (trace i) (t+1)) else none

def start (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    {T : ℕ} (trace : Token → Fin (T+1) → Flow.Exits.State A B) : Token → Option Vertex :=
  fun i => physicalState activeVertex blueVertex (stateAt (trace i) 0)

theorem stateAt_castSucc {S : Type*} {T : ℕ} (trace : Fin (T+1) → S) (t : Fin T) :
    stateAt trace t.val = trace t.castSucc := by
  unfold stateAt
  apply congrArg trace
  apply Fin.ext
  simp [Nat.min_eq_left (Nat.le_of_lt t.isLt)]

theorem stateAt_succ {S : Type*} {T : ℕ} (trace : Fin (T+1) → S) (t : Fin T) :
    stateAt trace (t.val+1) = trace t.succ := by
  unfold stateAt
  apply congrArg trace
  apply Fin.ext
  simp [Nat.min_eq_left (Nat.succ_le_of_lt t.isLt)]

/-- Positive terminal transitions cannot create a second distinct endpoint. -/
theorem move_between_distinct (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (t : ℕ) (a b : A ⊕ B) (hab : a ≠ b)
    (hpos : 0 < (L.kernel t (vertex a)).weight (vertex b)) :
    move activeVertex blueVertex (vertex a) (vertex b) =
      some (labelVertex activeVertex blueVertex a,labelVertex activeVertex blueVertex b) := by
  cases a with
  | inl a => exact move_vertex activeVertex blueVertex a b
  | inr a =>
    have heq := terminal_step_eq L t (some a) (vertex b) hpos
    exact False.elim (hab (vertex_injective heq).symm)

/-- The actual distinct-ID counter is the very edge-use event used by the
probability proof, on every positive-probability trajectory. -/
theorem mem_crossers_iff_usesEdge (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i))
    (a b : A ⊕ B) (hab : a ≠ b) (i : Token) :
    i ∈ WalkExecution.crossers (tape activeVertex blueVertex trace) T
      s(labelVertex activeVertex blueVertex a,labelVertex activeVertex blueVertex b) ↔
      usesEdge T a b (trace i) = true := by
  constructor
  · intro hi
    obtain ⟨t,ht,d,hr,he⟩ := (WalkExecution.mem_crossers _ _ _ _).mp hi
    have hm : move activeVertex blueVertex (stateAt (trace i) t)
        (stateAt (trace i) (t+1)) = some d := by simpa [tape,ht] using hr
    obtain ⟨u,v,hu,hv,hd⟩ := move_some activeVertex blueVertex _ _ d hm
    apply provenance_implies_edge_use activeVertex blueVertex hinjective T (trace i) a b
    refine ⟨⟨t,ht⟩,u,v,?_,?_,?_⟩
    · simpa using (stateAt_castSucc (trace i) ⟨t,ht⟩).symm.trans hu
    · simpa using (stateAt_succ (trace i) ⟨t,ht⟩).symm.trans hv
    · simpa only [← hd] using he
  · intro hi
    obtain ⟨t,horder⟩ := (decide_eq_true_eq.mp hi :
      ∃ t : Fin T, (trace i t.castSucc = vertex a ∧ trace i t.succ = vertex b) ∨
        (trace i t.castSucc = vertex b ∧ trace i t.succ = vertex a))
    have hp := (μ i).positive_trajectory_transition L.kernel T (trace i) (hpositive i) t
    apply (WalkExecution.mem_crossers _ _ _ _).mpr
    rcases horder with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [ha,hb] at hp
      refine ⟨t.val,t.isLt,(labelVertex activeVertex blueVertex a,
        labelVertex activeVertex blueVertex b),?_,rfl⟩
      simp only [tape,if_pos t.isLt,stateAt_castSucc,stateAt_succ,ha,hb]
      exact move_between_distinct L activeVertex blueVertex t.val a b hab hp
    · rw [hb,ha] at hp
      refine ⟨t.val,t.isLt,(labelVertex activeVertex blueVertex b,
        labelVertex activeVertex blueVertex a),?_,Sym2.eq_swap⟩
      simp only [tape,if_pos t.isLt,stateAt_castSucc,stateAt_succ,hb,ha]
      exact move_between_distinct L activeVertex blueVertex t.val b a (Ne.symm hab) hp

theorem crossers_eq_filter (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i))
    (a b : A ⊕ B) (hab : a ≠ b) :
    WalkExecution.crossers (tape activeVertex blueVertex trace) T
      s(labelVertex activeVertex blueVertex a,labelVertex activeVertex blueVertex b) =
      univ.filter (fun i => usesEdge T a b (trace i) = true) := by
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact mem_crossers_iff_usesEdge L activeVertex blueVertex hinjective T trace μ hpositive a b hab i

/-- At every still-active or successfully absorbed state, the concrete token
position agrees with the physical vertex carried by its labelled trajectory. -/
theorem idealPosition_matches (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i))
    (t : ℕ) (ht : t ≤ T) (i : Token) (v : A ⊕ B)
    (hstate : stateAt (trace i) t = vertex v) :
    WalkExecution.idealPosition (tape activeVertex blueVertex trace)
      (start activeVertex blueVertex trace) t i = some (labelVertex activeVertex blueVertex v) := by
  induction t generalizing v with
  | zero =>
    cases v <;> simp [WalkExecution.idealPosition,start,hstate,physicalState,vertex,labelVertex]
  | succ t ih =>
    have htT : t < T := by omega
    have hp := positive_at_step L (μ i) T (trace i) (hpositive i) t htT
    cases hs : stateAt (trace i) t with
    | inl u =>
      rw [WalkExecution.idealPosition]
      simp only [tape,if_pos htT,hs,hstate,move_vertex]
    | inr ob =>
      rw [hs] at hp
      have hnext := terminal_step_eq L t ob _ hp
      have hvertex : vertex v = .inr ob := hstate.symm.trans hnext
      have hprev : stateAt (trace i) t = vertex v := hs.trans hvertex.symm
      have hi := ih (by omega) v hprev
      rw [WalkExecution.idealPosition]
      simpa [tape,htT,hs,move] using hi

/-- The fixed trajectory representation generates requests only at the
token's current physical location, so it is implemented by local sends. -/
theorem locally_coherent (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i)) :
    WalkExecution.LocallyCoherent (tape activeVertex blueVertex trace)
      (start activeVertex blueVertex trace) T := by
  intro t ht i u v hr
  have hm : move activeVertex blueVertex (stateAt (trace i) t)
      (stateAt (trace i) (t+1)) = some (u,v) := by simpa [tape,ht] using hr
  obtain ⟨a,b,ha,_,hd⟩ := move_some activeVertex blueVertex _ _ (u,v) hm
  have hp := idealPosition_matches L activeVertex blueVertex T trace μ hpositive
    t (Nat.le_of_lt ht) i (.inl a) ha
  simpa only [labelVertex,(Prod.mk.inj hd).1] using hp

theorem crossers_card_eq_sum (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i))
    (a b : A ⊕ B) (hab : a ≠ b) :
    ((WalkExecution.crossers (tape activeVertex blueVertex trace) T
      s(labelVertex activeVertex blueVertex a,labelVertex activeVertex blueVertex b)).card : ℝ) =
      ∑ i, if usesEdge T a b (trace i) then (1 : ℝ) else 0 := by
  rw [crossers_eq_filter L activeVertex blueVertex hinjective T trace μ hpositive a b hab]
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem request_physical (G : SimpleGraph Vertex)
    (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hphysical : ∀ t (u : A) (v : A ⊕ B),
      0 < (L.kernel t (.inl u)).weight (vertex v) →
        G.Adj (activeVertex u) (labelVertex activeVertex blueVertex v))
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i))
    (t : ℕ) (ht : t < T) (i : Token) (d : Vertex × Vertex)
    (hr : tape activeVertex blueVertex trace t i = some d) : G.Adj d.1 d.2 := by
  have hm : move activeVertex blueVertex (stateAt (trace i) t)
      (stateAt (trace i) (t+1)) = some d := by simpa [tape,ht] using hr
  obtain ⟨u,v,hu,hv,hd⟩ := move_some activeVertex blueVertex _ _ d hm
  have hp := positive_at_step L (μ i) T (trace i) (hpositive i) t ht
  rw [hu,hv] at hp
  simpa only [← hd] using hphysical t u v hp

/-- Only actual graph edges can have nonempty counters. Thus checking all
directed graph edges is exactly the concrete undirected distinct-ID check. -/
theorem good_iff_graph_bound (G : SimpleGraph Vertex)
    (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (label : Vertex → A ⊕ B)
    (hlabel : ∀ v, labelVertex activeVertex blueVertex (label v) = v)
    (hphysical : ∀ t (u : A) (v : A ⊕ B),
      0 < (L.kernel t (.inl u)).weight (vertex v) →
        G.Adj (activeVertex u) (labelVertex activeVertex blueVertex v))
    (cap T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i)) :
    WalkExecution.Good cap (tape activeVertex blueVertex trace) T ↔
      ∀ u v, G.Adj u v →
        (∑ i, if usesEdge T (label u) (label v) (trace i) then (1 : ℝ) else 0) ≤ cap := by
  have hne : ∀ u v, G.Adj u v → label u ≠ label v := by
    intro u v hadj heq
    apply hadj.ne
    rw [← hlabel u,← hlabel v,heq]
  constructor
  · intro hg u v hadj
    rw [← crossers_card_eq_sum L activeVertex blueVertex hinjective T trace μ hpositive
      (label u) (label v) (hne u v hadj)]
    exact_mod_cast hg _
  · intro hg e
    by_cases hn : (WalkExecution.crossers (tape activeVertex blueVertex trace) T e).Nonempty
    · obtain ⟨i,hi⟩ := hn
      obtain ⟨t,ht,d,hr,he⟩ := (WalkExecution.mem_crossers _ _ _ _).mp hi
      have hadj := request_physical L G activeVertex blueVertex hphysical T trace μ hpositive
        t ht i d hr
      have hb := hg d.1 d.2 hadj
      rw [← crossers_card_eq_sum L activeVertex blueVertex hinjective T trace μ hpositive
        (label d.1) (label d.2) (hne d.1 d.2 hadj),hlabel,hlabel,he] at hb
      exact_mod_cast hb
    · have hz : WalkExecution.crossers (tape activeVertex blueVertex trace) T e = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hn
      simp [hz]

/-- The strict phase-kernel event is exactly the accept flag produced by the
actual capped walk. Checking it before ACK/finalization ensures those stages
need no further rejection: their route congestion is already certified. -/
theorem accepted_iff_graph_bound (G : SimpleGraph Vertex)
    (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (hinjective : Function.Injective (labelVertex activeVertex blueVertex))
    (label : Vertex → A ⊕ B)
    (hlabel : ∀ v, labelVertex activeVertex blueVertex (label v) = v)
    (hphysical : ∀ t (u : A) (v : A ⊕ B),
      0 < (L.kernel t (.inl u)).weight (vertex v) →
        G.Adj (activeVertex u) (labelVertex activeVertex blueVertex v))
    (cap T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B)
    (μ : Token → Distribution (Flow.Exits.State A B))
    (hpositive : ∀ i, 0 < (L.traces (μ i) T).weight (trace i)) :
    WalkExecution.Accepted cap (tape activeVertex blueVertex trace)
      (start activeVertex blueVertex trace) T ↔
      ∀ u v, G.Adj u v →
        (∑ i, if usesEdge T (label u) (label v) (trace i) then (1 : ℝ) else 0) ≤ cap := by
  rw [WalkExecution.accepted_iff_good]
  exact good_iff_graph_bound L G activeVertex blueVertex hinjective label hlabel hphysical
    cap T trace μ hpositive

theorem prefix_start (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B) (i : Token) (origin : A)
    (hstart : stateAt (trace i) 0 = .inl origin) :
    start activeVertex blueVertex trace i = some (activeVertex origin) := by
  simp [start,hstart,physicalState]

/-- The physical requests through a successful active prefix are exactly
the successive vertices used in the first-arrival graph-path proof. -/
theorem prefix_tape (activeVertex : A → Vertex) (blueVertex : B → Vertex)
    (T : ℕ) (trace : Token → Fin (T+1) → Flow.Exits.State A B) (i : Token)
    (origin : A) (finish : B) (length : ℕ) (hlen : length ≤ T)
    (hstart : stateAt (trace i) 0 = .inl origin)
    (hfinish : stateAt (trace i) length = .inr (some finish))
    (hactive : ∀ t < length, ∃ u : A, stateAt (trace i) t = .inl u) :
    ∀ t < length, tape activeVertex blueVertex trace t i =
      some (vertexTrace activeVertex blueVertex origin (trace i) t,
        vertexTrace activeVertex blueVertex origin (trace i) (t+1)) := by
  intro t ht
  have htT : t < T := ht.trans_le hlen
  obtain ⟨u,hu⟩ := hactive t ht
  have hnext : ∃ v : A ⊕ B, stateAt (trace i) (t+1) = vertex v := by
    by_cases hlast : t+1 = length
    · exact ⟨.inr finish,hlast ▸ hfinish⟩
    · obtain ⟨v,hv⟩ := hactive (t+1) (by omega)
      exact ⟨.inl v,hv⟩
  obtain ⟨v,hv⟩ := hnext
  rw [vertexTrace_eq_project activeVertex blueVertex origin (trace i) hstart t,
    vertexTrace_eq_project activeVertex blueVertex origin (trace i) hstart (t+1),hu,hv,
    project_vertex]
  simp only [tape,if_pos htT,hu,hv,move_vertex,project]

end Congest.TraceExecution
