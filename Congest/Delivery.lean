import Congest.RecordedHierarchy
import Congest.TracePaths
import Congest.Hierarchy
import Congest.PacketSchedule
import Congest.LocalSlots

/-!
# Retained routes and packet coverage of the concrete hierarchy

Successful tokens of a positive-probability phase outcome determine actual
simple graph paths, following immutable first-arrival pointers. The removal
rule supplies enough such paths for the packet partition. Blue endpoints
remain in the next set, which permits reverse hierarchy delivery.
-/

namespace Congest.Delivery

open scoped BigOperators
open Sampling Sampling.Flow.Exits PhaseKernel

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex Remaining : Type*} [Fintype Vertex] [DecidableEq Vertex]
variable [Fintype Remaining] [DecidableEq Remaining]

variable (cfg : PhaseKernel.Config Vertex Remaining)

abbrev Token (color : Remaining → Bool) := Config.RedOrigin color × Fin cfg.r

def successSet (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) : Finset (Fin cfg.r) :=
  Finset.univ.filter fun j => isSuccess (trace (origin, j) (Fin.last (8 * cfg.H))) = true

abbrev SuccessfulAt (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) :=
  {j : Fin cfg.r // isSuccess (trace (origin, j) (Fin.last (8 * cfg.H))) = true}

def successCount (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) : ℕ := (successSet cfg color trace origin).card

theorem successfulAt_card (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) :
    Fintype.card (SuccessfulAt cfg color trace origin) = successCount cfg color trace origin := by
  simp [SuccessfulAt, successCount, successSet, Fintype.card_subtype]

theorem successes_eq_count (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) :
    cfg.successes color trace origin = (successCount cfg color trace origin : ℝ) := by
  unfold Config.successes originSuccesses successCount successSet
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem removed_iff (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) :
    origin.val ∈ cfg.removedOrigins color trace ↔
      cfg.accepted color trace ∧ (cfg.r : ℝ) / 16 ≤ cfg.successes color trace origin := by
  simp only [Config.removedOrigins, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨o, ho, heq⟩
    have he : o = origin := Subtype.ext heq
    simpa only [he] using ho
  · intro h
    exact ⟨origin, h, rfl⟩

theorem removed_count_large (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) (hremoved : origin.val ∈ cfg.removedOrigins color trace) :
    cfg.r ≤ 16 * successCount cfg color trace origin := by
  have h := ((removed_iff cfg color trace origin).mp hremoved).2
  rw [successes_eq_count] at h
  have hreal : (cfg.r : ℝ) ≤ 16 * successCount cfg color trace origin := by linarith
  exact_mod_cast hreal

theorem removed_count_pos (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) (hremoved : origin.val ∈ cfg.removedOrigins color trace) :
    0 < successCount cfg color trace origin := by
  have := removed_count_large cfg color trace origin hremoved
  have := cfg.r_pos
  omega

theorem token_positive (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (i : Token cfg color) :
    0 < ((cfg.exits color).traces (cfg.initial color i) (8 * cfg.H)).weight (trace i) := by
  change 0 < (Sampling.Coloring.fair (V := Remaining)).weight color *
    (cfg.tokenLaw color).weight trace at hpositive
  have htoken : 0 < (cfg.tokenLaw color).weight trace := by
    rcases mul_pos_iff.mp hpositive with hp | hp
    · exact hp.2
    · have hn := (cfg.tokenLaw color).nonneg trace
      linarith
  change 0 < ∏ j, ((cfg.exits color).traces (cfg.initial color j) (8 * cfg.H)).weight (trace j)
    at htoken
  have hn := (Finset.prod_ne_zero_iff.mp htoken.ne') i (Finset.mem_univ _)
  exact lt_of_le_of_ne (((cfg.exits color).traces (cfg.initial color i) (8 * cfg.H)).nonneg (trace i))
    hn.symm

theorem successful_endpoint (color : Remaining → Bool) (trace : cfg.Trace color)
    (i : Token cfg color) (hsuccess : isSuccess (trace i (Fin.last (8 * cfg.H))) = true) :
    ∃ b : FlowBridge.Blue (cfg.blue color), trace i (Fin.last (8 * cfg.H)) = .inr (some b) := by
  cases hs : trace i (Fin.last (8 * cfg.H)) with
  | inl u => simp [hs, isSuccess] at hsuccess
  | inr b =>
      cases b with
      | none => simp [hs, isSuccess] at hsuccess
      | some b => exact ⟨b, rfl⟩

theorem labelVertex_eq_untag (color : Remaining → Bool)
    (v : NetworkMatrix.Row (cfg.blue color) ⊕ FlowBridge.Blue (cfg.blue color)) :
    TracePaths.labelVertex Subtype.val Subtype.val v = FlowBridge.untag (cfg.blue color) v := by
  cases v <;> rfl

structure PathData (color : Remaining → Bool) (trace : cfg.Trace color)
    (i : Token cfg color) where
  finish : FlowBridge.Blue (cfg.blue color)
  walk : cfg.graph.Walk finish.val (cfg.embed i.1.val)
  simple : walk.IsPath
  length_le : walk.length ≤ 8 * cfg.H
  firstBlueTime : ℕ
  firstBlueTime_le : firstBlueTime ≤ 8 * cfg.H
  follows : FirstArrival.Follows
    (FirstArrival.predecessor
      (TracePaths.vertexTrace Subtype.val Subtype.val (cfg.origin color i.1) (trace i)) firstBlueTime)
    walk
  provenance : ∀ e ∈ walk.edges, ∃ t : Fin (8 * cfg.H),
    ∃ u : NetworkMatrix.Row (cfg.blue color),
    ∃ v : NetworkMatrix.Row (cfg.blue color) ⊕ FlowBridge.Blue (cfg.blue color),
      trace i t.castSucc = .inl u ∧ trace i t.succ = vertex v ∧
        s(u.val, FlowBridge.untag (cfg.blue color) v) = e
  trace_start : TracePaths.stateAt (trace i) 0 = .inl (cfg.origin color i.1)
  trace_finish : TracePaths.stateAt (trace i) firstBlueTime = .inr (some finish)
  active_before : ∀ t < firstBlueTime,
    ∃ u : NetworkMatrix.Row (cfg.blue color), TracePaths.stateAt (trace i) t = .inl u
  support_visited : ∀ u ∈ walk.support,
    u ∈ FirstArrival.Visited
      (TracePaths.vertexTrace Subtype.val Subtype.val (cfg.origin color i.1) (trace i)) firstBlueTime

theorem pathData_nonempty (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (i : Token cfg color)
    (hsuccess : isSuccess (trace i (Fin.last (8 * cfg.H))) = true) :
    Nonempty (PathData cfg color trace i) := by
  obtain ⟨b, hb⟩ := successful_endpoint cfg color trace i hsuccess
  have hphysical (t : ℕ) (u : NetworkMatrix.Row (cfg.blue color))
      (v : NetworkMatrix.Row (cfg.blue color) ⊕ FlowBridge.Blue (cfg.blue color))
      (hp : 0 < ((cfg.exits color).kernel t (.inl u)).weight (vertex v)) :
      cfg.graph.Adj u.val (TracePaths.labelVertex Subtype.val Subtype.val v) := by
    have h := FlowBridge.positive_kernel_vertex_adj cfg.graph (cfg.red color) (cfg.blue color)
      (cfg.output color) (cfg.output_nonneg color) t u v hp
    change cfg.graph.Adj u.val (FlowBridge.untag (cfg.blue color) v) at h
    simpa only [labelVertex_eq_untag] using h
  have hp := token_positive cfg color trace hpositive i
  change 0 < ((cfg.exits color).traces
    (initialToken (cfg.origin color i.1) ((cfg.flow color).injection (cfg.origin color i.1) / cfg.r)
      (div_nonneg ((cfg.flow color).injection_nonneg _) (by positivity))
      ((div_le_one (by exact_mod_cast cfg.r_pos)).mpr (cfg.injection_bound color _)))
    (8 * cfg.H)).weight (trace i) at hp
  obtain ⟨length, htime, path, hpath, hlen, hfollows, hprovenance,
    hstart, hfinish, hactive, hsupport⟩ :=
    TracePaths.successful_trace_path_full (cfg.exits color) cfg.graph Subtype.val Subtype.val
      hphysical (cfg.origin color i.1)
      ((cfg.flow color).injection (cfg.origin color i.1) / cfg.r)
      (div_nonneg ((cfg.flow color).injection_nonneg _) (by positivity))
      ((div_le_one (by exact_mod_cast cfg.r_pos)).mpr (cfg.injection_bound color _))
      (8 * cfg.H) (trace i) b hp hb
  exact ⟨{
    finish := b
    walk := path
    simple := hpath
    length_le := hlen
    firstBlueTime := length
    firstBlueTime_le := htime
    follows := hfollows
    provenance := by simpa only [labelVertex_eq_untag] using hprovenance
    trace_start := hstart
    trace_finish := hfinish
    active_before := hactive
    support_visited := hsupport }⟩

def pathData (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (i : Token cfg color)
    (hsuccess : isSuccess (trace i (Fin.last (8 * cfg.H))) = true) :
    PathData cfg color trace i :=
  Classical.choice (pathData_nonempty cfg color trace hpositive i hsuccess)

abbrev Installed (color : Remaining → Bool) (trace : cfg.Trace color) :=
  {i : Token cfg color // i.1.val ∈ cfg.removedOrigins color trace ∧
    isSuccess (trace i (Fin.last (8 * cfg.H))) = true}

def installedPath (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (i : Installed cfg color trace) :
    PathData cfg color trace i.val := pathData cfg color trace hpositive i.val i.property.2

theorem blue_retained (color : Remaining → Bool) (trace : cfg.Trace color)
    (v : Vertex) (hv : v ∈ cfg.blue color) : v ∈ cfg.remainingVertices color trace := by
  rcases hv with rfl | ⟨o, rfl, hcolor⟩
  · exact cfg.source_mem_remainingVertices color trace
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_map.mpr
    refine ⟨o, ?_, rfl⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hremoved
    obtain ⟨red, _hred, heq⟩ := Finset.mem_map.mp hremoved
    change red.val = o at heq
    have hc : color o = true := by rw [← heq]; exact red.property
    simp_all

theorem installed_finish_retained (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (i : Installed cfg color trace) :
    (installedPath cfg color trace hpositive i).finish.val ∈ cfg.remainingVertices color trace :=
  blue_retained cfg color trace _ (installedPath cfg color trace hpositive i).finish.property

def successEquiv (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) :
    SuccessfulAt cfg color trace origin ≃ Fin (successCount cfg color trace origin) :=
  let e : SuccessfulAt cfg color trace origin ≃ {j // j ∈ successSet cfg color trace origin} :=
    { toFun := fun j => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩
      invFun := fun j => ⟨j.val, (Finset.mem_filter.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.trans ((successSet cfg color trace origin).orderIsoOfFin rfl).symm.toEquiv

def assignedPackets (color : Remaining → Bool) (trace : cfg.Trace color)
    (k : ℕ) (i : Installed cfg color trace) : Set (Fin k) :=
  {p | p.val % successCount cfg color trace i.val.1 =
    (successEquiv cfg color trace i.val.1 ⟨i.val.2, i.property.2⟩).val}

def route (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ)
    (i : Installed cfg color trace) : Hierarchy.Route Vertex (Fin k) where
  origin := cfg.embed i.val.1.val
  endpoint := (installedPath cfg color trace hpositive i).finish.val
  packets := assignedPackets cfg color trace k i

def routes (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ) :
    Set (Hierarchy.Route Vertex (Fin k)) := Set.range (route cfg color trace hpositive k)

def removedVertices (color : Remaining → Bool) (trace : cfg.Trace color) : Finset Vertex :=
  (cfg.removedOrigins color trace).map ⟨cfg.embed, cfg.embed_injective⟩

theorem packet_covered (color : Remaining → Bool) (trace : cfg.Trace color)
    (origin : Config.RedOrigin color) (hremoved : origin.val ∈ cfg.removedOrigins color trace)
    (k : ℕ) (packet : Fin k) :
    ∃ i : Installed cfg color trace,
      i.val.1 = origin ∧ packet ∈ assignedPackets cfg color trace k i := by
  have hpos := removed_count_pos cfg color trace origin hremoved
  let j : SuccessfulAt cfg color trace origin :=
    (successEquiv cfg color trace origin).symm
      ⟨packet.val % successCount cfg color trace origin, Nat.mod_lt _ hpos⟩
  let i : Installed cfg color trace := ⟨(origin, j.val), hremoved, j.property⟩
  refine ⟨i, rfl, ?_⟩
  change packet.val % successCount cfg color trace origin =
    (successEquiv cfg color trace origin j).val
  simp [j]

/-- The ordinal of a packet within its assigned path has the exact required
`16 * guess` bound. The only numeric input is `k ≤ r * guess`. -/
theorem packet_serial_lt (color : Remaining → Bool) (trace : cfg.Trace color)
    (k guess : ℕ) (hk : k ≤ cfg.r * guess) (i : Installed cfg color trace) (packet : Fin k) :
    packet.val / successCount cfg color trace i.val.1 < 16 * guess := by
  have hpos := removed_count_pos cfg color trace i.val.1 i.property.1
  have hbudget := Sampling.packet_budget hk
    (removed_count_large cfg color trace i.val.1 i.property.1)
  apply (Nat.div_lt_iff_lt_mul hpos).mpr
  exact packet.isLt.trans_le (by simpa only [Nat.mul_comm] using hbudget)

theorem current_partition (color : Remaining → Bool) (trace : cfg.Trace color) :
    (↑cfg.baseVertices : Set Vertex) ⊆
      (↑(cfg.remainingVertices color trace) : Set Vertex) ∪ ↑(removedVertices cfg color trace) := by
  intro v hv
  rcases Finset.mem_insert.mp hv with hs | hv
  · subst v
    exact Or.inl (cfg.source_mem_remainingVertices color trace)
  · obtain ⟨o, _ho, rfl⟩ := Finset.mem_map.mp hv
    by_cases hr : o ∈ cfg.removedOrigins color trace
    · exact Or.inr (Finset.mem_map.mpr ⟨o, hr, rfl⟩)
    · apply Or.inl
      apply Finset.mem_insert_of_mem
      exact Finset.mem_map.mpr ⟨o, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩

theorem routes_cover (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ) :
    ∀ v ∈ removedVertices cfg color trace, ∀ packet : Fin k,
      ∃ R ∈ routes cfg color trace hpositive k,
        R.origin = v ∧ R.endpoint ∈ cfg.remainingVertices color trace ∧ packet ∈ R.packets := by
  intro v hv packet
  obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨red, hred, heq⟩ := Finset.mem_map.mp ho
  change red.val = o at heq
  have hremoved : red.val ∈ cfg.removedOrigins color trace := by simpa only [heq] using ho
  obtain ⟨i, hi, hp⟩ := packet_covered cfg color trace red hremoved k packet
  refine ⟨route cfg color trace hpositive k i, ⟨i, rfl⟩, ?_, ?_, hp⟩
  · change cfg.embed i.val.1.val = cfg.embed o
    rw [hi, heq]
  · exact installed_finish_retained cfg color trace hpositive i

theorem reverse_phase_correct (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ)
    (known : Set (Vertex × Fin k))
    (hknown : Hierarchy.AllKnown (↑(cfg.remainingVertices color trace)) Set.univ known) :
    Hierarchy.AllKnown (↑cfg.baseVertices) Set.univ
      (Hierarchy.deliverPhase (routes cfg color trace hpositive k) known) := by
  apply Hierarchy.deliverPhase_correct (↑cfg.baseVertices) (↑(cfg.remainingVertices color trace))
    (↑(removedVertices cfg color trace)) Set.univ (routes cfg color trace hpositive k) known
    (current_partition cfg color trace)
  · intro v hv packet _hp
    exact routes_cover cfg color trace hpositive k v hv packet
  · exact hknown

theorem untag_label (color : Remaining → Bool) (v : Vertex) :
    FlowBridge.untag (cfg.blue color) (cfg.label color v) = v :=
  (FlowBridge.labelEquiv (cfg.blue color)).apply_symm_apply v

theorem installed_edge_use (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (i : Installed cfg color trace)
    (a b : Vertex) (he : s(a, b) ∈ (installedPath cfg color trace hpositive i).walk.edges) :
    usesEdge (8 * cfg.H) (cfg.label color a) (cfg.label color b) (trace i.val) = true := by
  have hinj : Function.Injective
      (TracePaths.labelVertex (Subtype.val : NetworkMatrix.Row (cfg.blue color) → Vertex)
        (Subtype.val : FlowBridge.Blue (cfg.blue color) → Vertex)) := by
    intro x y hxy
    apply FlowBridge.untag_injective (cfg.blue color)
    simpa only [labelVertex_eq_untag] using hxy
  apply TracePaths.provenance_implies_edge_use Subtype.val Subtype.val hinj
    (8 * cfg.H) (trace i.val) (cfg.label color a) (cfg.label color b)
  simpa only [labelVertex_eq_untag, untag_label] using
    (installedPath cfg color trace hpositive i).provenance (s(a, b)) he

theorem accepted_edge_count (color : Remaining → Bool) (trace : cfg.Trace color)
    (haccepted : cfg.accepted color trace) (e : cfg.graph.Dart) :
    Fintype.card {i : Token cfg color //
      usesEdge (8 * cfg.H) (cfg.label color e.fst) (cfg.label color e.snd) (trace i) = true} ≤
        cfg.cap := by
  have hsum : (∑ i : Token cfg color,
      if usesEdge (8 * cfg.H) (cfg.label color e.fst) (cfg.label color e.snd) (trace i)
        then (1 : ℝ) else 0) ≤ cfg.cap := le_of_not_gt (fun h => haccepted ⟨e, h⟩)
  have hcount :
      (Fintype.card {i : Token cfg color //
        usesEdge (8 * cfg.H) (cfg.label color e.fst) (cfg.label color e.snd) (trace i) = true} : ℝ) =
      ∑ i : Token cfg color,
        if usesEdge (8 * cfg.H) (cfg.label color e.fst) (cfg.label color e.snd) (trace i)
          then 1 else 0 := by
    rw [Fintype.card_subtype]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact_mod_cast hcount.trans_le hsum

theorem installed_congestion (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (e : Sym2 Vertex) :
    Fintype.card {i : Installed cfg color trace //
      e ∈ (installedPath cfg color trace hpositive i).walk.edges} ≤ cfg.cap := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    by_cases hadj : cfg.graph.Adj a b
    · by_cases haccepted : cfg.accepted color trace
      · let f : {i : Installed cfg color trace //
            s(a, b) ∈ (installedPath cfg color trace hpositive i).walk.edges} →
          {j : Token cfg color //
            usesEdge (8 * cfg.H) (cfg.label color a) (cfg.label color b) (trace j) = true} :=
          fun i => ⟨i.val.val, installed_edge_use cfg color trace hpositive i.val a b i.property⟩
        have hinj : Function.Injective f := by
          intro i j hij
          apply Subtype.ext
          apply Subtype.ext
          change (f i).val = (f j).val
          exact congrArg (fun z : {j : Token cfg color //
            usesEdge (8 * cfg.H) (cfg.label color a) (cfg.label color b) (trace j) = true} => z.val) hij
        exact (Fintype.card_le_of_injective f hinj).trans
          (accepted_edge_count cfg color trace haccepted ⟨(a, b), hadj⟩)
      · letI : IsEmpty (Installed cfg color trace) := ⟨fun i =>
          haccepted ((removed_iff cfg color trace i.val.1).mp i.property.1).1⟩
        simp
    · letI : IsEmpty {i : Installed cfg color trace //
          s(a, b) ∈ (installedPath cfg color trace hpositive i).walk.edges} :=
        ⟨fun i => hadj ((installedPath cfg color trace hpositive i.val).walk.adj_of_mem_edges i.property)⟩
      simp

def pathFamily (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ) :
    PacketSchedule.Family cfg.graph (Installed cfg color trace) (Fin k) where
  start i := (installedPath cfg color trace hpositive i).finish.val
  finish i := cfg.embed i.val.1.val
  walk i := (installedPath cfg color trace hpositive i).walk
  simple i := (installedPath cfg color trace hpositive i).simple
  packets := assignedPackets cfg color trace k
  ordinal i p := p.val / successCount cfg color trace i.val.1

variable [LocalSlots.Labeling Vertex]

/-- The token identifier is the supplied source identifier together with
an origin-local trial index, independent of the remaining set. -/
def tokenId (color : Remaining → Bool) (i : Token cfg color) : ℕ :=
  cfg.r * LocalSlots.Labeling.id (cfg.embed i.1.val) + i.2.val

theorem tokenId_injective (color : Remaining → Bool) : Function.Injective (tokenId cfg color) := by
  intro i j hij
  have hmod := congrArg (fun x => x % cfg.r) hij
  have htrial : i.2.val = j.2.val := by
    simpa only [tokenId, Nat.add_mod, Nat.mul_mod_right, zero_add,
      Nat.mod_eq_of_lt i.2.isLt, Nat.mod_eq_of_lt j.2.isLt] using hmod
  have hvertex : LocalSlots.Labeling.id (cfg.embed i.1.val) =
      LocalSlots.Labeling.id (cfg.embed j.1.val) := by
    unfold tokenId at hij
    rw [htrial] at hij
    exact Nat.mul_left_cancel cfg.r_pos (Nat.add_right_cancel hij)
  apply Prod.ext
  · apply Subtype.ext
    apply cfg.embed_injective
    exact LocalSlots.Labeling.id.injective hvertex
  · exact Fin.ext htrial

def edgeIds (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (e : Sym2 Vertex) : Finset ℕ :=
  (Finset.univ.filter fun i : Installed cfg color trace =>
    e ∈ (installedPath cfg color trace hpositive i).walk.edges).image
      (fun i => tokenId cfg color i.val)

def slot (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ) :
    (pathFamily cfg color trace hpositive k).Hop → ℕ :=
  fun h => LocalSlots.rank (edgeIds cfg color trace hpositive
    ((pathFamily cfg color trace hpositive k).edge h)) (tokenId cfg color h.1.val)

theorem hop_id_mem (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ)
    (h : (pathFamily cfg color trace hpositive k).Hop) :
    tokenId cfg color h.1.val ∈ edgeIds cfg color trace hpositive
      ((pathFamily cfg color trace hpositive k).edge h) := by
  apply Finset.mem_image.mpr
  refine ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact PacketSchedule.edgeAt_mem _ _ h.2.isLt

theorem slot_lt (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ)
    (h : (pathFamily cfg color trace hpositive k).Hop) :
    slot cfg color trace hpositive k h < cfg.cap := by
  have hids : (edgeIds cfg color trace hpositive
      ((pathFamily cfg color trace hpositive k).edge h)).card ≤ cfg.cap := by
    apply Finset.card_image_le.trans
    simpa only [Fintype.card_subtype] using installed_congestion cfg color trace hpositive
      ((pathFamily cfg color trace hpositive k).edge h)
  exact (LocalSlots.rank_lt_card _ _ (hop_id_mem cfg color trace hpositive k h)).trans_le hids

theorem slot_unique (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ)
    (h h' : (pathFamily cfg color trace hpositive k).Hop)
    (he : (pathFamily cfg color trace hpositive k).edge h =
      (pathFamily cfg color trace hpositive k).edge h')
    (hs : slot cfg color trace hpositive k h = slot cfg color trace hpositive k h') : h = h' := by
  have hm : tokenId cfg color h.1.val ∈ edgeIds cfg color trace hpositive
      ((pathFamily cfg color trace hpositive k).edge h') := by
    rw [← he]
    exact hop_id_mem cfg color trace hpositive k h
  have hr : LocalSlots.rank (edgeIds cfg color trace hpositive
      ((pathFamily cfg color trace hpositive k).edge h')) (tokenId cfg color h.1.val) =
      LocalSlots.rank (edgeIds cfg color trace hpositive
      ((pathFamily cfg color trace hpositive k).edge h')) (tokenId cfg color h'.1.val) := by
    simpa only [slot, he] using hs
  have hi : h.1 = h'.1 := Subtype.ext ((tokenId_injective cfg color)
    (LocalSlots.rank_injective _ hm (hop_id_mem cfg color trace hpositive k h') hr))
  rcases h with ⟨i, a⟩
  rcases h' with ⟨j, b⟩
  dsimp only at hi
  subst j
  have hab := PacketSchedule.edgeAt_injective
    (installedPath cfg color trace hpositive i).walk (installedPath cfg color trace hpositive i).simple a b he
  subst b
  rfl

theorem ordinal_injective (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ)
    (i : Installed cfg color trace) :
    Set.InjOn ((pathFamily cfg color trace hpositive k).ordinal i)
      ((pathFamily cfg color trace hpositive k).packets i) := by
  intro p hp q hq hpq
  change p.val % successCount cfg color trace i.val.1 = _ at hp
  change q.val % successCount cfg color trace i.val.1 = _ at hq
  change p.val / successCount cfg color trace i.val.1 =
    q.val / successCount cfg color trace i.val.1 at hpq
  apply Fin.ext
  calc
    p.val = p.val % successCount cfg color trace i.val.1 +
      successCount cfg color trace i.val.1 * (p.val / successCount cfg color trace i.val.1) :=
        (Nat.mod_add_div _ _).symm
    _ = q.val % successCount cfg color trace i.val.1 +
      successCount cfg color trace i.val.1 * (q.val / successCount cfg color trace i.val.1) := by
        rw [hp.trans hq.symm, hpq]
    _ = q.val := Nat.mod_add_div _ _

theorem cap_pos : 0 < cfg.cap := by
  have hn : (2 : ℝ) ≤ Fintype.card Vertex := by exact_mod_cast cfg.vertices_ge_two
  have hlog : 0 < Real.log (2 * (Fintype.card Vertex : ℝ)) := Real.log_pos (by linarith)
  have hcap : 0 < (cfg.cap : ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) hlog) cfg.cap_large
  exact_mod_cast hcap

def transmissions (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k : ℕ) :
    ℕ → Set (Vertex × Vertex × Fin k) :=
  (pathFamily cfg color trace hpositive k).transmissions cfg.cap (slot cfg color trace hpositive k)

theorem transmissions_adj (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k t : ℕ)
    (u v : Vertex) (packet : Fin k)
    (hm : (u, v, packet) ∈ transmissions cfg color trace hpositive k t) : cfg.graph.Adj u v :=
  (pathFamily cfg color trace hpositive k).transmissions_adj cfg.cap
    (slot cfg color trace hpositive k) t u v packet hm

theorem transmissions_capacity (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k t : ℕ)
    (m m' : Vertex × Vertex × Fin k)
    (hm : m ∈ transmissions cfg color trace hpositive k t)
    (hm' : m' ∈ transmissions cfg color trace hpositive k t)
    (he : s(m.1, m.2.1) = s(m'.1, m'.2.1)) : m = m' :=
  (pathFamily cfg color trace hpositive k).no_edge_collision cfg.cap (cap_pos cfg)
    (slot cfg color trace hpositive k) (slot_lt cfg color trace hpositive k)
    (slot_unique cfg color trace hpositive k) (ordinal_injective cfg color trace hpositive k)
    t m m' hm hm' he

def runPhase (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k guess : ℕ)
    (known : Set (Vertex × Fin k)) : Set (Vertex × Fin k) :=
  Communication.knowledge known (transmissions cfg color trace hpositive k)
    (cfg.cap * (8 * cfg.H + 16 * guess))

/-- Completing the explicit graph-local packet schedule restores every
vertex present before this phase. The knowledge recurrence only receives
a payload when its sender already knows that payload. -/
theorem runPhase_correct (color : Remaining → Bool) (trace : cfg.Trace color)
    (hpositive : 0 < cfg.law.weight ⟨color, trace⟩) (k guess : ℕ) (hk : k ≤ cfg.r * guess)
    (known : Set (Vertex × Fin k))
    (hknown : Hierarchy.AllKnown (↑(cfg.remainingVertices color trace)) Set.univ known) :
    Hierarchy.AllKnown (↑cfg.baseVertices) Set.univ
      (runPhase cfg color trace hpositive k guess known) := by
  intro v hv packet _hp
  rcases current_partition cfg color trace hv with hn | hr
  · exact (Communication.knowledge_mono known (transmissions cfg color trace hpositive k)
      (Nat.zero_le _)) (hknown v hn packet (Set.mem_univ _))
  · obtain ⟨R, ⟨i, rfl⟩, horigin, hendpoint, hpacket⟩ :=
      routes_cover cfg color trace hpositive k v hr packet
    have h := (pathFamily cfg color trace hpositive k).packet_delivered cfg.cap
      (8 * cfg.H) (16 * guess) (slot cfg color trace hpositive k)
      (slot_lt cfg color trace hpositive k)
      (fun j => (installedPath cfg color trace hpositive j).length_le)
      (fun j p _hp => packet_serial_lt cfg color trace k guess hk j p)
      known i packet hpacket (hknown _ hendpoint packet (Set.mem_univ _))
    change cfg.embed i.val.1.val = v at horigin
    change (cfg.embed i.val.1.val, packet) ∈ runPhase cfg color trace hpositive k guess known at h
    simpa only [horigin] using h

namespace Recorded

variable (setup : HierarchyKernel.Setup Vertex) (T : ℕ)
variable (history : RecordedHierarchy.History setup T)
variable (hpositive : 0 < (RecordedHierarchy.law setup T).weight history)

def phaseInput (t : Fin T) : HierarchyKernel.State setup.source :=
  RecordedHierarchy.current setup (history t.castSucc)

def phaseOutcome (t : Fin T) : setup.Outcome (phaseInput setup T history t) :=
  RecordedHierarchy.outcomeAt setup T history hpositive t

def phaseRoutes (k : ℕ) (t : Fin T) : Set (Hierarchy.Route Vertex (Fin k)) :=
  routes (setup.phaseConfig (phaseInput setup T history t))
    (phaseOutcome setup T history hpositive t).1 (phaseOutcome setup T history hpositive t).2
    (RecordedHierarchy.outcomeAt_positive setup T history hpositive t) k

def allRoutes (k : ℕ) (t : ℕ) : Set (Hierarchy.Route Vertex (Fin k)) :=
  if ht : t < T then phaseRoutes setup T history hpositive k ⟨t, ht⟩ else ∅

def W (t : ℕ) : Set Vertex :=
  ↑(RecordedHierarchy.current setup (TracePaths.stateAt history t)).val

theorem W_castSucc (t : Fin T) :
    W setup T history t.val = ↑(phaseInput setup T history t).val := by
  simp only [W, phaseInput, TracePaths.stateAt, Nat.min_eq_left (Nat.le_of_lt t.isLt)]
  rfl

theorem W_succ (t : Fin T) :
    W setup T history (t.val + 1) =
      ↑(setup.next (phaseInput setup T history t) (phaseOutcome setup T history hpositive t)).val := by
  have heq : TracePaths.stateAt history (t.val + 1) = history t.succ := by
    simp only [TracePaths.stateAt, Nat.min_eq_left (Nat.succ_le_of_lt t.isLt)]
    rfl
  rw [W, heq, RecordedHierarchy.next_at setup T history hpositive t]
  rfl

theorem phase_correct (k : ℕ) (t : Fin T) (known : Set (Vertex × Fin k))
    (hknown : Hierarchy.AllKnown (W setup T history (t.val + 1)) Set.univ known) :
    Hierarchy.AllKnown (W setup T history t.val) Set.univ
      (Hierarchy.deliverPhase (phaseRoutes setup T history hpositive k t) known) := by
  let input := phaseInput setup T history t
  let output := phaseOutcome setup T history hpositive t
  have hnext : W setup T history (t.val + 1) =
      ↑((setup.phaseConfig input).remainingVertices output.1 output.2) :=
    W_succ setup T history hpositive t
  have hbase : W setup T history t.val = ↑(setup.phaseConfig input).baseVertices := by
    rw [setup.baseVertices_eq]
    exact W_castSucc setup T history t
  rw [hnext] at hknown
  rw [hbase]
  exact reverse_phase_correct (setup.phaseConfig input) output.1 output.2
    (RecordedHierarchy.outcomeAt_positive setup T history hpositive t) k known hknown

include hpositive in
theorem W_initial : W setup T history 0 = Set.univ := by
  have hi := RecordedHierarchy.current_initial setup T history hpositive
  have hz : TracePaths.stateAt history 0 = history 0 := by simp [TracePaths.stateAt]
  rw [W, hz, hi]
  simp [HierarchyKernel.Setup.initial]

/-- Every positive sampled hierarchy that reaches its singleton source
provides complete retained-route coverage for all payloads, in reverse
phase order. Each route here was extracted from an actual successful token. -/
theorem broadcast_from_singleton (k : ℕ)
    (hterminal : (RecordedHierarchy.current setup (history (Fin.last T))).val = {setup.source}) :
    Hierarchy.AllKnown Set.univ Set.univ
      (Hierarchy.deliverDescending (allRoutes setup T history hpositive k) T
        {vp : Vertex × Fin k | vp.1 = setup.source}) := by
  have hterminalSet : W setup T history T = {setup.source} := by
    rw [W, TracePaths.at_last, hterminal]
    simp
  have hknown : Hierarchy.AllKnown (W setup T history T) Set.univ
      {vp : Vertex × Fin k | vp.1 = setup.source} := by
    intro v hv packet _hp
    simpa only [hterminalSet, Set.mem_singleton_iff] using hv
  have h := Hierarchy.deliverDescending_correct (W setup T history) Set.univ
    (allRoutes setup T history hpositive k) T (fun t ht known hk => by
      rw [allRoutes, dif_pos ht]
      exact phase_correct setup T history hpositive k ⟨t, ht⟩ known hk)
    {vp : Vertex × Fin k | vp.1 = setup.source} hknown
  rwa [W_initial setup T history hpositive] at h

end Recorded

end
end Congest.Delivery
