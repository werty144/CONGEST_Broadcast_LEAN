import Congest.Phase
import Congest.PhaseProbability
import Congest.ComputableGraph
import Congest.FlowBridge

/-!
# The concrete probability kernel for one hierarchy phase

This module runs the graph optimizer for each coloring, samples the explicit
independent labelled token trajectories, rejects an edge congestion overflow,
and applies the `r/16` removal rule at red origins. Its law is independent of
the path packing used to prove progress.

The congruence between this mathematical kernel and capped distributed
message buffers uses the separate `Capacity` and `FirstArrival` modules.
-/

namespace Congest.PhaseKernel

open scoped BigOperators
open Sampling

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex Remaining : Type*} [Fintype Vertex] [DecidableEq Vertex]
variable [Fintype Remaining] [DecidableEq Remaining]

structure Config (Vertex Remaining : Type*) [Fintype Vertex] [Fintype Remaining] where
  graph : SimpleGraph Vertex
  source : Vertex
  embed : Remaining → Vertex
  embed_injective : Function.Injective embed
  source_outside : ∀ o, embed o ≠ source
  r : ℕ
  H : ℕ
  cap : ℕ
  vertices_ge_two : 2 ≤ Fintype.card Vertex
  r_pos : 1 ≤ r
  r_le_vertices : r ≤ Fintype.card Vertex
  H_pos : 0 < H
  neighbors : ∀ v : Vertex, ∃ u, graph.Adj v u
  cap_large : 64 * Real.log (2 * (Fintype.card Vertex : ℝ)) ≤ cap

namespace Config

variable (cfg : Config Vertex Remaining)

abbrev RedOrigin (color : Remaining → Bool) := {o : Remaining // color o = true}
def red (color : Remaining → Bool) : Set Vertex := Phase.red cfg.embed color
def blue (color : Remaining → Bool) : Set Vertex := Phase.blue cfg.source cfg.embed color

theorem disjoint (color : Remaining → Bool) : Disjoint (cfg.red color) (cfg.blue color) :=
  Phase.red_blue_disjoint cfg.source cfg.embed cfg.embed_injective cfg.source_outside color

/-- The actual graph optimizer output, with no comparator supplied to it. -/
def output (color : Remaining → Bool) :
    NetworkMatrix.Variable cfg.graph (cfg.red color) (cfg.blue color) → ℝ :=
  ComputableGraph.output cfg.graph (cfg.red color) (cfg.blue color) cfg.r cfg.H
    cfg.vertices_ge_two cfg.r_pos cfg.r_le_vertices (cfg.disjoint color) cfg.neighbors

theorem output_nonneg (color : Remaining → Bool) : ∀ j, 0 ≤ cfg.output color j :=
  fun j => (ComputableGraph.output_feasible cfg.graph (cfg.red color) (cfg.blue color) cfg.r cfg.H
    cfg.vertices_ge_two cfg.r_pos cfg.r_le_vertices (cfg.disjoint color) cfg.neighbors cfg.H_pos j).1

theorem output_upper (color : Remaining → Bool) :
    ∀ j, cfg.output color j ≤ NetworkMatrix.upper cfg.graph (cfg.red color) (cfg.blue color) cfg.r j :=
  fun j => (ComputableGraph.output_feasible cfg.graph (cfg.red color) (cfg.blue color) cfg.r cfg.H
    cfg.vertices_ge_two cfg.r_pos cfg.r_le_vertices (cfg.disjoint color) cfg.neighbors cfg.H_pos j).2

def flow (color : Remaining → Bool) : Sampling.Flow (NetworkMatrix.Row (cfg.blue color)) :=
  FlowBridge.flow cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color) (cfg.output_nonneg color)

def exits (color : Remaining → Bool) : (cfg.flow color).Exits (FlowBridge.Blue (cfg.blue color)) :=
  FlowBridge.exits cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color) (cfg.output_nonneg color)

def origin (color : Remaining → Bool) (o : RedOrigin color) : NetworkMatrix.Row (cfg.blue color) :=
  ⟨cfg.embed o.val, fun hb => Set.disjoint_left.mp (cfg.disjoint color) ⟨o.val, rfl, o.property⟩ hb⟩

theorem origin_injective (color : Remaining → Bool) : Function.Injective (cfg.origin color) := by
  intro a b hab
  apply Subtype.ext
  exact cfg.embed_injective (congrArg Subtype.val hab)

theorem injection_bound (color : Remaining → Bool) (v : NetworkMatrix.Row (cfg.blue color)) :
    (cfg.flow color).injection v ≤ cfg.r :=
  FlowBridge.injectionValue_le cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color)
    (by positivity) (cfg.output_upper color) v

theorem injection_support (color : Remaining → Bool) (v : NetworkMatrix.Row (cfg.blue color))
    (hv : ¬∃ o, cfg.origin color o = v) : (cfg.flow color).injection v = 0 := by
  apply FlowBridge.injectionValue_zero cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color) v
  rintro ⟨o, ho, hc⟩
  exact hv ⟨⟨o, hc⟩, Subtype.ext ho⟩

def initial (color : Remaining → Bool) (i : RedOrigin color × Fin cfg.r) :
    Distribution (Flow.Exits.State (NetworkMatrix.Row (cfg.blue color)) (FlowBridge.Blue (cfg.blue color))) :=
  Flow.Exits.initialTrialsAt (cfg.origin color) cfg.r cfg.r_pos (cfg.injection_bound color) i

abbrev Trace (color : Remaining → Bool) :=
  (RedOrigin color × Fin cfg.r) → Fin (8 * cfg.H + 1) →
    Flow.Exits.State (NetworkMatrix.Row (cfg.blue color)) (FlowBridge.Blue (cfg.blue color))

def tokenLaw (color : Remaining → Bool) : Distribution (cfg.Trace color) :=
  Distribution.independent (fun i => (cfg.exits color).traces (cfg.initial color i) (8 * cfg.H))

def successes (color : Remaining → Bool) (trace : cfg.Trace color) (o : RedOrigin color) : ℝ :=
  Flow.Exits.originSuccesses cfg.r (8 * cfg.H) trace o

def label (color : Remaining → Bool) (v : Vertex) :
    NetworkMatrix.Row (cfg.blue color) ⊕ FlowBridge.Blue (cfg.blue color) :=
  (FlowBridge.labelEquiv (cfg.blue color)).symm v

def accepted (color : Remaining → Bool) (trace : cfg.Trace color) : Prop :=
  ¬∃ e : cfg.graph.Dart, (cfg.cap : ℝ) <
    ∑ i, if Flow.Exits.usesEdge (8 * cfg.H) (cfg.label color e.fst) (cfg.label color e.snd) (trace i)
      then 1 else 0

def removed (color : Remaining → Bool) (trace : cfg.Trace color) : ℕ :=
  Distribution.removedCount (cfg.accepted color) (cfg.successes color) cfg.r trace

def removedOrigins (color : Remaining → Bool) (trace : cfg.Trace color) : Finset Remaining :=
  (Finset.univ.filter fun o : RedOrigin color =>
    cfg.accepted color trace ∧ (cfg.r : ℝ) / 16 ≤ cfg.successes color trace o).map
      (Function.Embedding.subtype _)

def remainingOrigins (color : Remaining → Bool) (trace : cfg.Trace color) : Finset Remaining :=
  Finset.univ \ cfg.removedOrigins color trace

def baseVertices : Finset Vertex :=
  insert cfg.source (Finset.univ.map ⟨cfg.embed, cfg.embed_injective⟩)

def remainingVertices (color : Remaining → Bool) (trace : cfg.Trace color) : Finset Vertex :=
  insert cfg.source ((cfg.remainingOrigins color trace).map ⟨cfg.embed, cfg.embed_injective⟩)

theorem removedOrigins_card (color : Remaining → Bool) (trace : cfg.Trace color) :
    (cfg.removedOrigins color trace).card = cfg.removed color trace := by
  simp [removedOrigins, removed, Distribution.removedCount]

theorem remainingOrigins_card (color : Remaining → Bool) (trace : cfg.Trace color) :
    (cfg.remainingOrigins color trace).card = Fintype.card Remaining - cfg.removed color trace := by
  unfold remainingOrigins
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, cfg.removedOrigins_card]

theorem source_mem_remainingVertices (color : Remaining → Bool) (trace : cfg.Trace color) :
    cfg.source ∈ cfg.remainingVertices color trace := Finset.mem_insert_self _ _

theorem remainingVertices_subset (color : Remaining → Bool) (trace : cfg.Trace color) :
    cfg.remainingVertices color trace ⊆ cfg.baseVertices := by
  apply Finset.insert_subset_insert
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

theorem remainingVertices_card (color : Remaining → Bool) (trace : cfg.Trace color) :
    (cfg.remainingVertices color trace).card =
      Fintype.card Remaining - cfg.removed color trace + 1 := by
  have hs : cfg.source ∉ (cfg.remainingOrigins color trace).map
      (⟨cfg.embed, cfg.embed_injective⟩ : Remaining ↪ Vertex) := by
    intro h
    obtain ⟨o, _ho, heq⟩ := Finset.mem_map.mp h
    exact cfg.source_outside o heq
  unfold remainingVertices
  rw [Finset.card_insert_of_notMem hs, Finset.card_map, cfg.remainingOrigins_card]

def law : Distribution (Σ color : Remaining → Bool, cfg.Trace color) :=
  (Sampling.Coloring.fair (V := Remaining)).sigma cfg.tokenLaw

theorem expected_successes (color : Remaining → Bool) :
    (cfg.tokenLaw color).expect (fun trace => ∑ o, cfg.successes color trace o) =
      (cfg.flow color).successes (8 * cfg.H) :=
  (cfg.exits color).expected_trial_origin_successes (cfg.origin color) (cfg.origin_injective color)
    cfg.r (8 * cfg.H) cfg.r_pos (cfg.injection_bound color) (cfg.injection_support color)

theorem dart_count_le : Fintype.card cfg.graph.Dart ≤ (Fintype.card Vertex) ^ 2 := by
  simpa only [Fintype.card_prod, pow_two] using
    Fintype.card_le_of_injective (SimpleGraph.Dart.toProd (G := cfg.graph))
      SimpleGraph.Dart.toProd_injective

theorem rejection_small (color : Remaining → Bool) :
    (cfg.tokenLaw color).expect (fun trace => if cfg.accepted color trace then 0 else 1) < 1 / 32 := by
  have hinit := Flow.Exits.initialTrialsAt_active (B := FlowBridge.Blue (cfg.blue color))
    (cfg.origin color) (cfg.origin_injective color) cfg.r cfg.r_pos
    (cfg.injection_bound color) (cfg.injection_support color)
  have hdistinct (e : cfg.graph.Dart) : cfg.label color e.fst ≠ cfg.label color e.snd := by
    intro hh
    have hv : e.fst = e.snd := (FlowBridge.labelEquiv (cfg.blue color)).symm.injective hh
    exact e.fst_ne_snd hv
  have hcap (e : cfg.graph.Dart) :=
    FlowBridge.undirectedArc_le_eight cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color)
      (cfg.output_nonneg color) (cfg.output_upper color) (cfg.label color e.fst) (cfg.label color e.snd)
  have hh := (cfg.exits color).congestion_probability_small (cfg.initial color) hinit (8 * cfg.H)
    (fun e : cfg.graph.Dart => cfg.label color e.fst)
    (fun e : cfg.graph.Dart => cfg.label color e.snd) hdistinct hcap
    (Fintype.card Vertex : ℝ) cfg.cap
    (by exact_mod_cast cfg.vertices_ge_two) (by exact_mod_cast cfg.dart_count_le) cfg.cap_large
  have hi (trace : cfg.Trace color) : (if cfg.accepted color trace then (0 : ℝ) else 1) =
      (if ∃ e : cfg.graph.Dart, (cfg.cap : ℝ) <
        ∑ i, if Flow.Exits.usesEdge (8 * cfg.H) (cfg.label color e.fst)
          (cfg.label color e.snd) (trace i) then 1 else 0 then 1 else 0) := by
    unfold accepted
    split_ifs <;> simp_all
  simp_rw [hi]
  exact hh

/-- The concrete token distribution has at least half the comparator size
in expected successful tokens. The zero-size case uses nonnegativity and
does not demand an optimizer guarantee outside its stated range. -/
theorem successes_from_comparator {Index : Type*} [Fintype Index]
    (color : Remaining → Bool) (P : PathComparator.Family cfg.graph Index)
    (hP : PathComparator.IsComparator P (cfg.red color) (cfg.blue color) cfg.r cfg.H 4) :
    (Fintype.card Index : ℝ) / 2 ≤
      (cfg.tokenLaw color).expect (fun trace => ∑ o, cfg.successes color trace o) := by
  by_cases hz : Fintype.card Index = 0
  · simp only [hz, Nat.cast_zero, zero_div]
    apply Distribution.expect_nonneg
    intro trace
    apply Finset.sum_nonneg
    intro o _
    unfold successes Flow.Exits.originSuccesses
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  · have hpos : 0 < Fintype.card Index := Nat.pos_of_ne_zero hz
    rw [cfg.expected_successes]
    apply (cfg.flow color).success_ge_half_comparator cfg.H cfg.H_pos
    change (FlowBridge.flow cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color)
      (cfg.output_nonneg color)).objective cfg.H ≤ _
    rw [FlowBridge.objective_eq cfg.graph (cfg.red color) (cfg.blue color) (cfg.output color)
      (cfg.output_nonneg color) (cfg.disjoint color) cfg.H]
    exact ComputableGraph.output_bound cfg.graph (cfg.red color) (cfg.blue color) cfg.r cfg.H
      cfg.vertices_ge_two cfg.r_pos cfg.r_le_vertices (cfg.disjoint color) cfg.neighbors cfg.H_pos P hP hpos

/-- A short-path packing gives the `31/32` contraction for the actual
optimizer/coloring/token law above. No phase progress axiom is used. -/
theorem contraction_from_packing {Index : Type*} [Fintype Index]
    (P : PathComparator.Family cfg.graph Index)
    (hpath : ∀ i, (P.walk i).IsPath)
    (hlength : ∀ i, (P.walk i).length ≤ cfg.H)
    (hcongestion : ∀ e, P.congestion e ≤ 4)
    (hmany : ∀ v, cfg.r ≤ P.incidentCount (cfg.embed v))
    (hdifferent : ∀ i, P.start i ≠ P.finish i)
    (hvertices : ∀ i, (P.start i = cfg.source ∨ ∃ v, cfg.embed v = P.start i) ∧
      (P.finish i = cfg.source ∨ ∃ v, cfg.embed v = P.finish i)) :
    cfg.law.expect (fun w => ((Fintype.card Remaining - cfg.removed w.1 w.2 : ℕ) : ℝ)) ≤
      (31 / 32) * Fintype.card Remaining := by
  obtain ⟨endpoint, _hdistinct, hcomparators, hcolor⟩ := Phase.comparator_from_packing
    cfg.source cfg.embed cfg.embed_injective cfg.source_outside P cfg.r cfg.H 4
    hpath hlength hcongestion hmany hdifferent hvertices
  apply Distribution.phase_contraction (Sampling.Coloring.fair (V := Remaining)) cfg.tokenLaw
    cfg.successes cfg.accepted cfg.r (Fintype.card Remaining)
    (fun color => (Phase.comparatorSize cfg.source cfg.embed endpoint color : ℝ))
  · exact_mod_cast cfg.r_pos
  · intro color
    exact Fintype.card_subtype_le _
  · intro color trace o
    exact Flow.Exits.originSuccesses_le cfg.r (8 * cfg.H) trace o
  · exact hcolor
  · intro color
    obtain ⟨Q, _hstart, hQ⟩ := hcomparators color
    exact cfg.successes_from_comparator color Q hQ
  · intro color
    exact (cfg.rejection_small color).le

end Config

end

end Congest.PhaseKernel
