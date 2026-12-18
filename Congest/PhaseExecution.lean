import Congest.TraceExecution
import Congest.Delivery

/-!
# Operational realization of the hierarchy phase law

The protocol first performs the capped walk, then checks the local distinct-ID
counters and overflow flags by aggregation and broadcast. Rejected phases
retain no paths. Accepted phases acknowledge the successful routes and then
finalize the retained subset; their inherited congestion bound prevents any
further loss. The stricter check is made before ACK/finalization.
-/

noncomputable section

namespace Congest.PhaseExecution

attribute [local instance] Classical.propDecidable

open Sampling Sampling.Flow.Exits PhaseKernel
open Finset

variable {Vertex Remaining : Type*} [Fintype Vertex] [DecidableEq Vertex]
  [Fintype Remaining] [DecidableEq Remaining]

variable (cfg : PhaseKernel.Config Vertex Remaining) (color : Remaining → Bool)

/-- Any fixed injective token-ID order suffices for deterministic truncation. -/
def tokenOrder (ids : Vertex ↪ ℕ) : LinearOrder (Delivery.Token cfg color) :=
  LinearOrder.lift' (fun i : Delivery.Token cfg color => toLex (ids (cfg.embed i.1.val),i.2.val)) (by
    intro a b hab
    have hpair := congrArg ofLex hab
    apply Prod.ext
    · apply Subtype.ext
      exact cfg.embed_injective (ids.injective (congrArg Prod.fst hpair))
    · apply Fin.ext
      exact congrArg Prod.snd hpair)

variable [LinearOrder (Delivery.Token cfg color)]

def request (trace : cfg.Trace color) : WalkExecution.Tape (Delivery.Token cfg color) Vertex :=
  TraceExecution.tape Subtype.val Subtype.val trace

def starts (trace : cfg.Trace color) : Delivery.Token cfg color → Option Vertex :=
  TraceExecution.start Subtype.val Subtype.val trace

def execution (trace : cfg.Trace color) (t : ℕ) :
    WalkExecution.State (Delivery.Token cfg color) Vertex :=
  WalkExecution.capped cfg.cap (request cfg color trace) (starts cfg color trace) t

theorem labels_injective : Function.Injective
    (TracePaths.labelVertex (Subtype.val : NetworkMatrix.Row (cfg.blue color) → Vertex)
      (Subtype.val : FlowBridge.Blue (cfg.blue color) → Vertex)) := by
  intro a b h
  exact FlowBridge.untag_injective (cfg.blue color)
    (by simpa only [Delivery.labelVertex_eq_untag] using h)

theorem label_inverse (v : Vertex) :
    TracePaths.labelVertex Subtype.val Subtype.val (cfg.label color v) = v := by
  rw [Delivery.labelVertex_eq_untag]
  exact (FlowBridge.labelEquiv (cfg.blue color)).apply_symm_apply v

theorem physical (t : ℕ) (u : NetworkMatrix.Row (cfg.blue color))
    (v : NetworkMatrix.Row (cfg.blue color) ⊕ FlowBridge.Blue (cfg.blue color))
    (hp : 0 < ((cfg.exits color).kernel t (.inl u)).weight (vertex v)) :
    cfg.graph.Adj u.val (TracePaths.labelVertex Subtype.val Subtype.val v) := by
  rw [Delivery.labelVertex_eq_untag]
  exact FlowBridge.positive_kernel_vertex_adj cfg.graph (cfg.red color) (cfg.blue color)
    (cfg.output color) (cfg.output_nonneg color) t u v hp

/-- Exact identification of the mathematical phase event with the result of
the actual finite capped execution, for every outcome in the phase law's support. -/
theorem acceptance (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) :
    WalkExecution.Accepted cfg.cap (request cfg color trace) (starts cfg color trace) (8*cfg.H) ↔
      cfg.accepted color trace := by
  unfold request starts
  rw [TraceExecution.accepted_iff_graph_bound (cfg.exits color) cfg.graph Subtype.val Subtype.val
    (labels_injective cfg color) (cfg.label color) (label_inverse cfg color) (physical cfg color)
    cfg.cap (8*cfg.H) trace (cfg.initial color) (Delivery.token_positive cfg color trace hpositive)]
  constructor
  · intro hb hfail
    obtain ⟨e,he⟩ := hfail
    exact (not_lt_of_ge (hb e.fst e.snd e.adj)) he
  · intro ha u v hadj
    apply le_of_not_gt
    intro hbad
    exact ha ⟨⟨(u,v),hadj⟩,hbad⟩

theorem local_senders (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (t : ℕ) (ht : t < 8*cfg.H) (u v : Vertex) (i : Delivery.Token cfg color)
    (hqueue : i ∈ WalkExecution.queues (request cfg color trace) t (execution cfg color trace t) (u,v)) :
    (execution cfg color trace t).location i = some u := by
  apply WalkExecution.queued_token_at_sender cfg.cap _ _ (8*cfg.H) _ t ht u v i hqueue
  exact TraceExecution.locally_coherent (cfg.exits color) Subtype.val Subtype.val
    (8*cfg.H) trace (cfg.initial color) (Delivery.token_positive cfg color trace hpositive)

theorem physical_requests (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (t : ℕ) (ht : t < 8*cfg.H) (i : Delivery.Token cfg color) (d : Vertex × Vertex)
    (hr : request cfg color trace t i = some d) : cfg.graph.Adj d.1 d.2 := by
  exact TraceExecution.request_physical (cfg.exits color) cfg.graph Subtype.val Subtype.val
    (physical cfg color) (8*cfg.H) trace (cfg.initial color)
    (Delivery.token_positive cfg color trace hpositive) t ht i d hr

/-- The canonical path data used by payload delivery follows the actual
stored walk predecessors, so no global route choice is needed by ACK sends. -/
theorem path_follows_actual (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Delivery.Token cfg color) (p : Delivery.PathData cfg color trace i) :
    FirstArrival.Follows
      (WalkExecution.localPredecessor (execution cfg color trace (8*cfg.H)) i) p.walk := by
  have ha := (acceptance cfg color trace hpositive).mpr haccepted
  have hs := TraceExecution.prefix_start Subtype.val Subtype.val (8*cfg.H) trace i
    (cfg.origin color i.1) p.trace_start
  have ht := TraceExecution.prefix_tape Subtype.val Subtype.val (8*cfg.H) trace i
    (cfg.origin color i.1) p.finish p.firstBlueTime p.firstBlueTime_le
    p.trace_start p.trace_finish p.active_before
  apply WalkExecution.follows_congr_on_support p.follows
  intro v hv
  exact (WalkExecution.accepted_localPredecessor_eq cfg.cap _ _ (8*cfg.H) p.firstBlueTime
    p.firstBlueTime_le ha
    (TracePaths.vertexTrace Subtype.val Subtype.val (cfg.origin color i.1) (trace i)) i
    hs ht v (p.support_visited v hv)).symm

theorem path_origin_previous (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Delivery.Token cfg color) (p : Delivery.PathData cfg color trace i) :
    (execution cfg color trace (8*cfg.H)).previous (cfg.embed i.1.val) i = none := by
  have ha := (acceptance cfg color trace hpositive).mpr haccepted
  rw [execution,WalkExecution.capped_eq_unlimited_of_no_overflow cfg.cap _ _ (8*cfg.H)
    ha.1 (8*cfg.H) le_rfl]
  apply WalkExecution.unlimited_previous_origin
  exact TraceExecution.prefix_start Subtype.val Subtype.val (8*cfg.H) trace i
    (cfg.origin color i.1) p.trace_start

theorem path_previous_step (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Delivery.Token cfg color) (p : Delivery.PathData cfg color trace i)
    (k : ℕ) (hk : k < p.walk.length) :
    (execution cfg color trace (8*cfg.H)).previous (p.walk.getVert k) i =
      some (p.walk.getVert (k+1)) := by
  have ha := (acceptance cfg color trace hpositive).mpr haccepted
  have hs := TraceExecution.prefix_start Subtype.val Subtype.val (8*cfg.H) trace i
    (cfg.origin color i.1) p.trace_start
  have ht := TraceExecution.prefix_tape Subtype.val Subtype.val (8*cfg.H) trace i
    (cfg.origin color i.1) p.finish p.firstBlueTime p.firstBlueTime_le
    p.trace_start p.trace_finish p.active_before
  have hne : p.walk.getVert k ≠ cfg.embed i.1.val := by
    intro heq
    have ht' : k = p.walk.length := by
      apply p.simple.getVert_injOn
      · exact Nat.le_of_lt hk
      · exact Nat.le_refl _
      · exact heq.trans p.walk.getVert_length.symm
    omega
  have hv := p.support_visited _ (p.walk.getVert_mem_support k)
  have heq := WalkExecution.accepted_previous_eq_first_arrival cfg.cap _ _ (8*cfg.H)
    p.firstBlueTime p.firstBlueTime_le ha
    (TracePaths.vertexTrace Subtype.val Subtype.val (cfg.origin color i.1) (trace i)) i
    hs ht (p.walk.getVert k) hv hne
  rw [RouteExecution.follows_getVert p.follows k hk] at heq
  exact heq

theorem successful_token_at_blue (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Delivery.Token cfg color) (p : Delivery.PathData cfg color trace i) :
    (execution cfg color trace (8*cfg.H)).location i = some p.finish.val := by
  have ha := (acceptance cfg color trace hpositive).mpr haccepted
  have hlast := TracePaths.terminal_persists (cfg.exits color) (TracePaths.stateAt (trace i))
    (8*cfg.H) p.firstBlueTime (8*cfg.H)
    (TracePaths.positive_at_step (cfg.exits color) (cfg.initial color i) (8*cfg.H) (trace i)
      (Delivery.token_positive cfg color trace hpositive i))
    p.firstBlueTime_le le_rfl (some p.finish) p.trace_finish
  rw [execution,WalkExecution.capped_eq_unlimited_of_no_overflow cfg.cap _ _ (8*cfg.H)
      ha.1 (8*cfg.H) le_rfl,WalkExecution.unlimited_location]
  exact TraceExecution.idealPosition_matches (cfg.exits color) Subtype.val Subtype.val
    (8*cfg.H) trace (cfg.initial color) (Delivery.token_positive cfg color trace hpositive)
    (8*cfg.H) le_rfl i (.inr p.finish) hlast

abbrev Successful (trace : cfg.Trace color) :=
  {i : Delivery.Token cfg color // isSuccess (trace i (Fin.last (8*cfg.H))) = true}

def ackData (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (i : Successful cfg color trace) : Delivery.PathData cfg color trace i.val :=
  Delivery.pathData cfg color trace hpositive i.val i.property

def ackActive (trace : cfg.Trace color) : Finset (Successful cfg color trace) :=
  if cfg.accepted color trace then univ else ∅

theorem ack_edge_use (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (i : Successful cfg color trace) (a b : Vertex)
    (he : s(a,b) ∈ (ackData cfg color trace hpositive i).walk.edges) :
    usesEdge (8*cfg.H) (cfg.label color a) (cfg.label color b) (trace i.val) = true := by
  apply TracePaths.provenance_implies_edge_use Subtype.val Subtype.val (labels_injective cfg color)
    (8*cfg.H) (trace i.val) (cfg.label color a) (cfg.label color b)
  simpa only [Delivery.labelVertex_eq_untag,Delivery.untag_label] using
    (ackData cfg color trace hpositive i).provenance (s(a,b)) he

/-- Congestion is bounded for all successful ACKs, including those from
origins that will subsequently keep too few paths and therefore stay active. -/
theorem ack_congestion (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (e : Sym2 Vertex) :
    (RouteExecution.pathUsers (ackActive cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk) e).card ≤ cfg.cap := by
  by_cases ha : cfg.accepted color trace
  · simp only [ackActive,if_pos ha,RouteExecution.pathUsers]
    rw [← Fintype.card_subtype]
    induction e using Sym2.inductionOn with
    | hf a b =>
      by_cases hadj : cfg.graph.Adj a b
      · let f : {i : Successful cfg color trace //
            s(a,b) ∈ (ackData cfg color trace hpositive i).walk.edges} →
          {j : Delivery.Token cfg color //
            usesEdge (8*cfg.H) (cfg.label color a) (cfg.label color b) (trace j) = true} :=
          fun i => ⟨i.val.val,ack_edge_use cfg color trace hpositive i.val a b i.property⟩
        have hinj : Function.Injective f := by
          intro i j hij
          apply Subtype.ext
          apply Subtype.ext
          change (f i).val = (f j).val
          exact congrArg (fun z : {j : Delivery.Token cfg color //
            usesEdge (8*cfg.H) (cfg.label color a) (cfg.label color b) (trace j) = true} => z.val) hij
        exact (Fintype.card_le_of_injective f hinj).trans
          (Delivery.accepted_edge_count cfg color trace ha ⟨(a,b),hadj⟩)
      · letI : IsEmpty {i : Successful cfg color trace //
            s(a,b) ∈ (ackData cfg color trace hpositive i).walk.edges} :=
          ⟨fun i => hadj ((ackData cfg color trace hpositive i.val).walk.adj_of_mem_edges i.property)⟩
        simp
  · simp [ackActive,ha,RouteExecution.pathUsers]

def ackExecution (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (t : ℕ) : WalkExecution.State (Successful cfg color trace) Vertex :=
  WalkExecution.capped cfg.cap
    (RouteExecution.tape (ackActive cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.length)
      (fun i => (ackData cfg color trace hpositive i).walk.getVert))
    (RouteExecution.start (ackActive cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.getVert)) t

/-- Every successful token's ACK reaches its own red origin, so the removal
threshold counts exactly the successful IDs locally received there. -/
theorem acknowledgements_delivered (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Successful cfg color trace) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).location i =
      some (cfg.embed i.val.1.val) := by
  apply RouteExecution.paths_delivered cfg.cap (ackActive cfg color trace)
    (fun i => (ackData cfg color trace hpositive i).walk) (8*cfg.H)
    (ack_congestion cfg color trace hpositive) i
  · simp [ackActive,haccepted]
  · exact (ackData cfg color trace hpositive i).length_le

theorem acknowledgement_next_pointer (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Successful cfg color trace) (k : ℕ) (hk : 0 < k)
    (hklen : k ≤ (ackData cfg color trace hpositive i).walk.length) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).previous
      ((ackData cfg color trace hpositive i).walk.getVert k) i =
      some ((ackData cfg color trace hpositive i).walk.getVert (k-1)) := by
  apply RouteExecution.path_local_pointer cfg.cap (ackActive cfg color trace)
    (fun i => (ackData cfg color trace hpositive i).walk) (8*cfg.H)
    (ack_congestion cfg color trace hpositive) i
  · simp [ackActive,haccepted]
  · exact (ackData cfg color trace hpositive i).length_le
  · exact (ackData cfg color trace hpositive i).simple
  · exact hk
  · exact hklen

/-- The timestamp stored locally by the actual ACK execution is the hop
distance from blue required by the payload schedule. -/
theorem acknowledgement_hop (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Successful cfg color trace) (k : ℕ)
    (hk : k ≤ (ackData cfg color trace hpositive i).walk.length) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).firstTime
      ((ackData cfg color trace hpositive i).walk.getVert k) i = some k := by
  apply RouteExecution.path_firstTime cfg.cap (ackActive cfg color trace)
    (fun i => (ackData cfg color trace hpositive i).walk) (8*cfg.H)
    (ack_congestion cfg color trace hpositive) i
  · simp [ackActive,haccepted]
  · exact (ackData cfg color trace hpositive i).length_le
  · exact (ackData cfg color trace hpositive i).simple
  · exact hk

/-- The successful IDs an origin actually receives in the ACK stage. The ID
contains its origin, so acknowledgements passing through another red vertex
are not counted there. -/
def actualSuccessSet (trace : cfg.Trace color) (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (o : Config.RedOrigin color) : Finset (Fin cfg.r) :=
  univ.filter fun j => ∃ hs : isSuccess (trace (o,j) (Fin.last (8*cfg.H))) = true,
    (⟨(o,j),hs⟩ : Successful cfg color trace) ∈
      (ackExecution cfg color trace hpositive (8*cfg.H)).seen (cfg.embed o.val)

theorem actualSuccessSet_eq (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (o : Config.RedOrigin color) :
    actualSuccessSet cfg color trace hpositive o = Delivery.successSet cfg color trace o := by
  ext j
  simp only [actualSuccessSet,Delivery.successSet,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hs,_⟩
    exact hs
  · intro hs
    refine ⟨hs,?_⟩
    exact WalkExecution.capped_location_seen cfg.cap _ _ (8*cfg.H) (⟨(o,j),hs⟩ : Successful cfg color trace) (cfg.embed o.val)
      (acknowledgements_delivered cfg color trace hpositive haccepted ⟨(o,j),hs⟩)

def actualRemovedOrigins (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) : Finset Remaining :=
  (univ.filter fun o : Config.RedOrigin color =>
    WalkExecution.Accepted cfg.cap (request cfg color trace) (starts cfg color trace) (8*cfg.H) ∧
      (cfg.r : ℝ)/16 ≤ (actualSuccessSet cfg color trace hpositive o).card).map
    (Function.Embedding.subtype _)

/-- The mathematical hierarchy removes exactly the origins removed by the
post-check local ACK counts of the implemented phase. -/
theorem actualRemovedOrigins_eq (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) :
    actualRemovedOrigins cfg color trace hpositive = cfg.removedOrigins color trace := by
  unfold actualRemovedOrigins Config.removedOrigins
  simp_rw [acceptance cfg color trace hpositive]
  by_cases ha : cfg.accepted color trace
  · simp_rw [actualSuccessSet_eq cfg color trace hpositive ha,
      Delivery.successes_eq_count,Delivery.successCount]
  · simp [ha]

def kept (trace : cfg.Trace color) : Finset (Successful cfg color trace) :=
  univ.filter fun i => i.val.1.val ∈ cfg.removedOrigins color trace

theorem kept_subset_ackActive (trace : cfg.Trace color) :
    kept cfg color trace ⊆ ackActive cfg color trace := by
  intro i hi
  have ha := ((Delivery.removed_iff cfg color trace i.val.1).mp (mem_filter.mp hi).2).1
  simp [ackActive,ha]

def finalizationExecution (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (t : ℕ) :
    WalkExecution.State (Successful cfg color trace) Vertex :=
  WalkExecution.capped cfg.cap
    (RouteExecution.tape (kept cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.reverse.length)
      (fun i => (ackData cfg color trace hpositive i).walk.reverse.getVert))
    (RouteExecution.start (kept cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.reverse.getVert)) t

/-- Every kept-path finalization reaches its original blue endpoint. -/
theorem finalization_delivered (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (i : Successful cfg color trace) (hi : i ∈ kept cfg color trace) :
    (finalizationExecution cfg color trace hpositive (8*cfg.H)).location i =
      some (ackData cfg color trace hpositive i).finish.val := by
  exact RouteExecution.finalization_delivered cfg.cap (ackActive cfg color trace) (kept cfg color trace)
    (kept_subset_ackActive cfg color trace) (fun i => (ackData cfg color trace hpositive i).walk)
    (8*cfg.H) (ack_congestion cfg color trace hpositive) i hi
    (ackData cfg color trace hpositive i).length_le

/-- Every finalization send follows the next pointer actually stored when
the ACK traversed the same simple path in the opposite direction. -/
theorem finalization_uses_ack_pointer (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (i : Successful cfg color trace) (hi : i ∈ kept cfg color trace)
    (t : ℕ) (ht : t < (ackData cfg color trace hpositive i).walk.length) :
    (ackExecution cfg color trace hpositive (8*cfg.H)).previous
      ((ackData cfg color trace hpositive i).walk.reverse.getVert t) i =
      some ((ackData cfg color trace hpositive i).walk.reverse.getVert (t+1)) := by
  have ha := ((Delivery.removed_iff cfg color trace i.val.1).mp (mem_filter.mp hi).2).1
  simp only [SimpleGraph.Walk.getVert_reverse]
  have h := acknowledgement_next_pointer cfg color trace hpositive ha i
    ((ackData cfg color trace hpositive i).walk.length-t) (by omega) (by omega)
  convert h using 1 <;> congr 2 <;> omega

/-- A successful ACK step is a local predecessor lookup in the actual walk
records. The full route is used only in the proof of its behavior. -/
theorem acknowledgement_uses_walk_pointer (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (haccepted : cfg.accepted color trace)
    (i : Successful cfg color trace) (t : ℕ)
    (ht : t < (ackData cfg color trace hpositive i).walk.length) :
    WalkExecution.localPredecessor (execution cfg color trace (8*cfg.H)) i.val
      ((ackData cfg color trace hpositive i).walk.getVert t) =
        (ackData cfg color trace hpositive i).walk.getVert (t+1) := by
  exact RouteExecution.follows_getVert
    (path_follows_actual cfg color trace hpositive haccepted i.val
      (ackData cfg color trace hpositive i)) t ht

set_option maxHeartbeats 800000 in
/-- Finalization creates records exactly on the kept canonical routes.
Deleting every ID without a finalization record implements garbage collection. -/
theorem finalization_records (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩)
    (i : Successful cfg color trace) (v : Vertex) :
    i ∈ (finalizationExecution cfg color trace hpositive (8*cfg.H)).seen v ↔
      i ∈ kept cfg color trace ∧ v ∈ (ackData cfg color trace hpositive i).walk.support := by
  have hb : ∀ e, (RouteExecution.pathUsers (kept cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.reverse) e).card ≤ cfg.cap := by
    intro e
    exact (card_le_card (RouteExecution.reverse_pathUsers_subset (ackActive cfg color trace)
      (kept cfg color trace) (kept_subset_ackActive cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk) e)).trans
      (ack_congestion cfg color trace hpositive e)
  simpa only [finalizationExecution, SimpleGraph.Walk.support_reverse, List.mem_reverse,
    SimpleGraph.Walk.length_reverse] using RouteExecution.path_seen_iff cfg.cap (kept cfg color trace)
    (fun i => (ackData cfg color trace hpositive i).walk.reverse) (8*cfg.H) hb i
    (by simpa using (ackData cfg color trace hpositive i).length_le) v

theorem finalization_edge_users (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color,trace⟩) (e : Sym2 Vertex) :
    (finalizationExecution cfg color trace hpositive (8*cfg.H)).users e =
      (kept cfg color trace).filter (fun i => e ∈ (ackData cfg color trace hpositive i).walk.edges) := by
  have hb : ∀ e, (RouteExecution.pathUsers (kept cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.reverse) e).card ≤ cfg.cap := by
    intro e
    exact (card_le_card (RouteExecution.reverse_pathUsers_subset (ackActive cfg color trace)
      (kept cfg color trace) (kept_subset_ackActive cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk) e)).trans
      (ack_congestion cfg color trace hpositive e)
  simpa only [finalizationExecution,RouteExecution.pathUsers,SimpleGraph.Walk.edges_reverse,
    List.mem_reverse,SimpleGraph.Walk.length_reverse] using
    RouteExecution.path_users_eq cfg.cap (kept cfg color trace)
      (fun i => (ackData cfg color trace hpositive i).walk.reverse) (8*cfg.H) hb
      (fun i _ => by simpa using (ackData cfg color trace hpositive i).length_le) e

end Congest.PhaseExecution
