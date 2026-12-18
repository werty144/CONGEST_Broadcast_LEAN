import Congest.NodeOptimizerSetup
import Congest.FlowBridge
import Congest.LocalRandomness

/-!
# Final flow exchange and a uniform local sampling policy

The only communicated values are final optimizer grid indices. Decoding and
all probabilities are computed from the node's own indices and one inbox.
-/

namespace Congest.NodeFlow

open Finset
open NodeOptimizer NodeOptimizerRefinement
open NetworkMatrix ComputableGraph ComputableSteps ComputableLocality ComputableProtocol

universe u

abbrev Index (n : ℕ) := Fin (4096 * n^5 + 1)

def index (n : ℕ) (q : ℚ) : Index n :=
  ⟨min (4096 * n^5) (Int.floor (q / outputDelta n)).toNat, by
    exact Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

def value (n : ℕ) (i : Index n) : ℚ := outputDelta n * (i.val : ℚ)

theorem value_nonneg (n : ℕ) (i : Index n) : 0 ≤ value n i := by
  unfold value outputDelta
  positivity

theorem value_zero (n : ℕ) : value n 0 = 0 := by simp [value]

@[ext] structure LocalFlow (n : ℕ) (Port : Type u) where
  blue : Bool
  outgoing : Port → Index n
  incoming : Port → Index n
  injection : Index n

def extract {n : ℕ} {Port : Type u} (N : ℕ) (frame : Frame n Port) : LocalFlow n Port where
  blue := frame.context.blue
  outgoing p := if frame.context.blue then 0 else index n (arcOutput frame N p)
  incoming _ := 0
  injection := if frame.context.red then index n (injectionOutput frame N) else 0

abbrev State (Id : Type u) (n : ℕ) (view : NetworkProgram.View Id) :=
  LocalFlow n (NetworkProgram.Port view)

def flowRound (Id : Type u) (n : ℕ) :
    NetworkProgram.LocalRound (State Id n) (State Id n) (ULift.{u} (Index n)) where
  send _ frame p := some ⟨frame.outgoing p⟩
  update _ frame inbox :=
    { frame with incoming := fun p => ((inbox p).map ULift.down).getD 0 }

def indexEncoding (n : ℕ) : ULift.{u} (Index n) ↪ Fin (2^(Wire.outputBits n)) :=
  Equiv.ulift.toEmbedding.trans (Fin.castLEEmb (Wire.output_alphabet n))

def exchangeProgram (Id : Type u) (n : ℕ) :
    NetworkProgram.Program Id (State Id n) (State Id n) :=
  .exchange (ULift.{u} (Index n)) (Wire.outputBits n) (indexEncoding n) (flowRound Id n)

def program (Id : Type u) (n H : ℕ) :
    NetworkProgram.Program Id (NodeState Id n) (State Id n) :=
  .seq (NodeOptimizerSetup.program Id n H)
    (.seq (.local (fun _ frame => extract (Parameters.iterations n H) frame)) (exchangeProgram Id n))

theorem program_rounds (Id : Type u) [Fintype Id] [DecidableEq Id] (n H : ℕ) :
    (program Id n H).rounds = 2 + 4 * Parameters.iterations n H * Parameters.alternations n := by
  simp only [program, NetworkProgram.Program.rounds, NodeOptimizerSetup.program_rounds,
    exchangeProgram, Nat.zero_add]
  omega

theorem program_round_bound (Id : Type u) [Fintype Id] [DecidableEq Id]
    {n H : ℕ} (hn : 2 ≤ n) (hH : 0 < H) :
    (program Id n H).rounds ≤ Parameters.optimizerRounds n H := by
  rw [program_rounds]
  have ht := Parameters.iterations_pos hn hH
  unfold Parameters.optimizerRounds
  nlinarith

theorem program_bit_bound (Id : Type u) [Fintype Id] [DecidableEq Id] {n H : ℕ} (hn : 2 ≤ n) :
    (program Id n H).maxBits ≤ 111 * Nat.clog 2 n := by
  simp only [program, NetworkProgram.Program.maxBits, exchangeProgram, Nat.zero_max]
  apply max_le
  · exact (NodeOptimizerSetup.program_bit_bound Id n H).trans (Wire.triple_bits_le hn)
  · have h := Wire.output_bits_le hn
    omega

/-- Rational quantities used by the local token sampler. -/
def LocalFlow.outflow {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) : ℚ :=
  ∑ p, value n (f.outgoing p)

def LocalFlow.inflow {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) : ℚ :=
  ∑ p, value n (f.incoming p)

def LocalFlow.capacity {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) : ℚ :=
  max f.outflow (value n f.injection + f.inflow)

def LocalFlow.weight {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) : Option Port → ℚ
  | none => 1 - f.outflow / f.capacity
  | some p => value n (f.outgoing p) / f.capacity

theorem LocalFlow.outflow_nonneg {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) :
    0 ≤ f.outflow := Finset.sum_nonneg fun p _ => value_nonneg n (f.outgoing p)

theorem LocalFlow.capacity_nonneg {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) :
    0 ≤ f.capacity := f.outflow_nonneg.trans (le_max_left _ _)

theorem LocalFlow.weight_nonneg {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port)
    (p : Option Port) : 0 ≤ f.weight p := by
  cases p with
  | none =>
    change 0 ≤ 1 - f.outflow / f.capacity
    rcases eq_or_lt_of_le f.capacity_nonneg with hz | hp
    · simp [← hz]
    · exact sub_nonneg.mpr ((div_le_one hp).mpr (le_max_left _ _))
  | some p => exact div_nonneg (value_nonneg _ _) f.capacity_nonneg

theorem LocalFlow.weight_total {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) :
    ∑ p, f.weight p = 1 := by
  simp only [Fintype.sum_option, LocalFlow.weight, ← Finset.sum_div]
  unfold LocalFlow.outflow
  ring

/-- The probability law is the real interpretation of explicitly computed
rational weights on just this node's incident ports. -/
noncomputable def LocalFlow.law {n : ℕ} {Port : Type u} [Fintype Port] (f : LocalFlow n Port) :
    Sampling.Distribution (Option Port) where
  weight p := f.weight p
  nonneg p := by exact_mod_cast f.weight_nonneg p
  total := by exact_mod_cast f.weight_total

noncomputable def LocalFlow.idLaw {Id : Type u} [Fintype Id] {n : ℕ}
    (view : NetworkProgram.View Id) (f : State Id n view) : Sampling.Distribution (Option Id) :=
  f.law.map (Option.map Subtype.val)

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]
variable (P : NetProblem G red blue) (r H : ℕ) (hr : 0 < r) (hrn : r ≤ P.n)

theorem index_optimizer (hH : 0 < H) (j : Variable G red blue) :
    (index P.n (ComputableSteps.optimize P H j)).val = outputIndex P H j := by
  have hδ : (outputDelta P.n : ℚ) ≠ 0 := by
    unfold outputDelta
    have := P.n_pos
    positivity
  rw [← output_decode P H hH j]
  simp only [index, mul_div_cancel_left₀ _ hδ, Int.floor_natCast, Int.toNat_natCast]
  exact Nat.min_eq_right (output_index_bound P H hH j)

theorem value_index_optimizer (hH : 0 < H) (j : Variable G red blue) :
    value P.n (index P.n (ComputableSteps.optimize P H j)) = ComputableSteps.optimize P H j := by
  rw [value, index_optimizer G red blue P H hH, output_decode P H hH]

/-- Canonical local final indices. The outgoing/injection entries belong to
this vertex; the incoming entries are learned by the following exchange. -/
def ownFlow (x : Variable G red blue → Index P.n) (v : V) : State V P.n (NetworkProgram.Program.view G v) where
  blue := decide (v ∈ blue)
  outgoing p := if hv : v ∉ blue then x (.inl (portArc G blue v hv p)) else 0
  incoming _ := 0
  injection := if hv : v ∈ red then x (.inr ⟨v, hv⟩) else 0

def fullFlow (x : Variable G red blue → Index P.n) : NetworkProgram.Program.Global G (State V P.n) :=
  fun v => { ownFlow G red blue P x v with
    incoming := fun p => (ownFlow G red blue P x p.val).outgoing (NetworkProgram.Program.reversePort G v p) }

theorem flowRound_own (x : Variable G red blue → Index P.n) :
    NetworkProgram.Program.roundEval G (flowRound V P.n) (ownFlow G red blue P x) =
      fullFlow G red blue P x := rfl

theorem extract_outerMemory
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r) :
    (fun v => extract (Parameters.iterations P.n H)
      (outerMemory G red blue P r H hr hrn (Parameters.iterations P.n H) v)) =
      ownFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) := by
  have hout : outputAt G red blue P
      (outerMemory G red blue P r H hr hrn (Parameters.iterations P.n H))
      (Parameters.iterations P.n H) = ComputableSteps.optimize P H :=
    (outerMemory_output G red blue P r H hr hrn).trans
      (UniformProtocol.uniformOutput_eq G red blue P r H hA hU)
  funext v
  apply LocalFlow.ext
  · rfl
  · funext p
    change (if decide (v ∈ blue) then 0 else index P.n (arcOutput _ _ p)) =
      (if hv : v ∉ blue then index P.n (ComputableSteps.optimize P H (.inl (portArc G blue v hv p))) else 0)
    by_cases hv : v ∈ blue
    · simp [hv]
    · simp only [hv, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, ↓reduceDIte]
      have h := congrFun hout (.inl (portArc G blue v hv p))
      change arcOutput _ _ p = _ at h
      simpa only [portArc] using congrArg (index P.n) h
  · rfl
  · change (if decide (v ∈ red) then index P.n (injectionOutput _ _) else 0) =
      (if hv : v ∈ red then index P.n (ComputableSteps.optimize P H (.inr ⟨v, hv⟩)) else 0)
    by_cases hv : v ∈ red
    · simp only [hv, decide_true, if_true, ↓reduceDIte]
      have h := congrFun hout (.inr ⟨v, hv⟩)
      change injectionOutput _ _ = _ at h
      rw [h]
    · simp [hv]

/-- Both initial colors and final incoming flow values are learned by actual
one-round neighbor exchanges surrounding the proved optimizer program. -/
theorem program_eval
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (choices : (program V P.n H).Choices) :
    (program V P.n H).eval G (NodeOptimizerSetup.initial G red blue P r H hr hrn) choices =
      fullFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) := by
  simp only [program, NodeOptimizerSetup.program, NetworkProgram.Program.eval_seq,
    NetworkProgram.Program.eval_exchange, NetworkProgram.Program.eval_local, exchangeProgram]
  rw [NodeOptimizerSetup.colorRound_eval, optimizer_eval G red blue P r H hr hrn hU hc hd,
    extract_outerMemory G red blue P r H hr hrn hA hU]
  rfl

noncomputable def realVector (x : Variable G red blue → Index P.n) : Variable G red blue → ℝ :=
  fun j => value P.n (x j)

theorem realVector_nonneg (x : Variable G red blue → Index P.n) (j : Variable G red blue) :
    0 ≤ realVector G red blue P x j := by
  unfold realVector
  exact_mod_cast value_nonneg P.n (x j)

noncomputable def actualFlow (x : Variable G red blue → Index P.n) : Sampling.Flow (Row blue) :=
  FlowBridge.flow G red blue (realVector G red blue P x) (realVector_nonneg G red blue P x)

theorem fullFlow_outflow (x : Variable G red blue → Index P.n) (v : Row blue) :
    ((fullFlow G red blue P x v.val).outflow : ℝ) = (actualFlow G red blue P x).outflow v := by
  have hh := congrArg (fun q : ℚ => (q : ℝ))
    (LocalRecipes.sum_at_tail G blue v (fun e => value P.n (x (.inl e))))
  push_cast at hh
  simp only [cast_deltaQ] at hh
  have hflow : (actualFlow G red blue P x).outflow v =
      ∑ e : Arc G blue, delta v e.val.1 * realVector G red blue P x (.inl e) := by
    convert FlowBridge.outflow_eq G red blue (realVector G red blue P x)
      (realVector_nonneg G red blue P x) v using 1
    · unfold actualFlow Sampling.Flow.outflow
      congr 1
      apply Finset.sum_congr
      · ext a; simp
      · intro a _; rfl
    · apply Finset.sum_congr
      · ext a; simp
      · intro a _; rfl
  rw [hflow]
  have hsum : (∑ e : Arc G blue, delta v e.val.1 * realVector G red blue P x (.inl e)) =
      ∑ p : Neighbor G v.val, (value P.n (x (.inl (LocalRecipes.outgoing G blue v p))) : ℝ) := by
    convert hh using 1
  rw [hsum]
  have he := (NetworkProgram.Program.portEquivNeighbor G v.val).sum_comp
    (fun p => (value P.n (x (.inl (LocalRecipes.outgoing G blue v p))) : ℝ))
  simpa only [LocalFlow.outflow, fullFlow, ownFlow, v.property, not_false_eq_true, ↓reduceDIte,
    Rat.cast_sum, portArc, LocalRecipes.outgoing, NetworkProgram.Program.portEquivNeighbor,
    realVector] using he

theorem fullFlow_inflow (x : Variable G red blue → Index P.n) (v : Row blue) :
    ((fullFlow G red blue P x v.val).inflow : ℝ) = (actualFlow G red blue P x).inflow v := by
  let e := NetworkProgram.Program.portEquivNeighbor G v.val
  let embed : LocalRecipes.IncomingNeighbor G blue v → NetworkProgram.Port (NetworkProgram.Program.view G v.val) :=
    fun u => e.symm u.val
  have hinj : Function.Injective embed := by
    intro u w h
    apply Subtype.ext
    exact e.symm.injective h
  have hsum : (∑ u : LocalRecipes.IncomingNeighbor G blue v,
      value P.n (x (.inl (LocalRecipes.incoming G blue v u)))) =
      (fullFlow G red blue P x v.val).inflow := by
    apply Fintype.sum_of_injective embed hinj
    · intro p hp
      have hb : p.val ∈ blue := by
        by_contra hnb
        apply hp
        exact ⟨⟨e p, hnb⟩, rfl⟩
      simp [fullFlow, ownFlow, hb, value_zero]
    · intro u
      simp [embed, e, fullFlow, ownFlow, NetworkProgram.Program.portEquivNeighbor,
        NetworkProgram.Program.reversePort, u.property, portArc, LocalRecipes.incoming]
  have hh := congrArg (fun q : ℚ => (q : ℝ))
    (LocalRecipes.sum_at_head G blue v (fun e => value P.n (x (.inl e))))
  push_cast at hh
  simp only [cast_deltaQ] at hh
  have hflow : (actualFlow G red blue P x).inflow v =
      ∑ e : Arc G blue, delta v e.val.2 * realVector G red blue P x (.inl e) := by
    convert FlowBridge.inflow_eq G red blue (realVector G red blue P x)
      (realVector_nonneg G red blue P x) v using 1
    · unfold actualFlow Sampling.Flow.inflow
      apply Finset.sum_congr
      · ext a; simp
      · intro a _; rfl
    · apply Finset.sum_congr
      · ext a; simp
      · intro a _; rfl
  rw [← hsum, hflow]
  push_cast
  convert hh.symm using 1

theorem fullFlow_injection (x : Variable G red blue → Index P.n) (v : Row blue) :
    (value P.n (fullFlow G red blue P x v.val).injection : ℝ) =
      (actualFlow G red blue P x).injection v := by
  by_cases hv : v.val ∈ red
  · simp [actualFlow, FlowBridge.flow, FlowBridge.injectionValue, fullFlow, ownFlow, hv, realVector]
  · simp [actualFlow, FlowBridge.flow, FlowBridge.injectionValue, fullFlow, ownFlow, hv, value_zero]

theorem fullFlow_capacity (x : Variable G red blue → Index P.n) (v : Row blue) :
    ((fullFlow G red blue P x v.val).capacity : ℝ) = (actualFlow G red blue P x).capacity v := by
  simp only [LocalFlow.capacity, Rat.cast_max, Rat.cast_add, fullFlow_outflow,
    fullFlow_inflow, fullFlow_injection, Sampling.Flow.capacity]

theorem fullFlow_outgoing (x : Variable G red blue → Index P.n) (v : Row blue)
    (p : NetworkProgram.Port (NetworkProgram.Program.view G v.val)) :
    (value P.n ((fullFlow G red blue P x v.val).outgoing p) : ℝ) =
      FlowBridge.edgeValue G red blue (realVector G red blue P x) v p.val := by
  simp [fullFlow, ownFlow, v.property, FlowBridge.edgeValue, NetworkProgram.Program.port_adj G v.val p,
    realVector, portArc]

def physicalState : Sampling.Flow.Exits.State (Row blue) (FlowBridge.Blue blue) → Option V
  | .inl v => some v.val
  | .inr (some b) => some b.val
  | .inr none => none

noncomputable def exits (x : Variable G red blue → Index P.n) :
    (actualFlow G red blue P x).Exits (FlowBridge.Blue blue) where
  arc v b := FlowBridge.edgeValue G red blue (realVector G red blue P x) v b.val
  nonneg v b := FlowBridge.edgeValue_nonneg G red blue (realVector G red blue P x)
    (realVector_nonneg G red blue P x) v b.val
  total v := by
    unfold actualFlow FlowBridge.flow
    apply Finset.sum_congr
    · ext a; simp
    · intro a _; rfl

theorem fullFlow_weight_none (x : Variable G red blue → Index P.n) (v : Row blue) :
    (fullFlow G red blue P x v.val).law.weight none = (actualFlow G red blue P x).kill v := by
  simp only [LocalFlow.law, LocalFlow.weight, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
    fullFlow_outflow, fullFlow_capacity, Sampling.Flow.kill]

theorem fullFlow_weight_some (x : Variable G red blue → Index P.n) (v : Row blue)
    (p : NetworkProgram.Port (NetworkProgram.Program.view G v.val)) :
    (fullFlow G red blue P x v.val).law.weight (some p) =
      FlowBridge.edgeValue G red blue (realVector G red blue P x) v p.val /
        (actualFlow G red blue P x).capacity v := by
  simp only [LocalFlow.law, LocalFlow.weight, Rat.cast_div, fullFlow_outgoing, fullFlow_capacity]

theorem neighbor_weight_sum (x : Variable G red blue → Index P.n) (v : Row blue) (f : Option V → ℝ) :
    (∑ p : NetworkProgram.Port (NetworkProgram.Program.view G v.val),
      (FlowBridge.edgeValue G red blue (realVector G red blue P x) v p.val /
        (actualFlow G red blue P x).capacity v) * f (some p.val)) =
      ∑ w : V, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v w /
        (actualFlow G red blue P x).capacity v) * f (some w) := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro w hw
    have hn : ¬ G.Adj v.val w := by
      intro ha
      exact hw ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩, rfl⟩
    simp [FlowBridge.edgeValue, hn]
  · intro p; rfl

/-- Equality of every observable of the local rational sampler and the
paper's labelled pseudoflow step after labels are replaced by physical IDs. -/
theorem fullFlow_law_expect (x : Variable G red blue → Index P.n) (v : Row blue)
    (f : Option V → ℝ) :
    (fullFlow G red blue P x v.val).law.expect (fun p => f (p.map Subtype.val)) =
      ((exits G red blue P x).step v).expect (fun s => f (physicalState blue s)) := by
  have hleft : (fullFlow G red blue P x v.val).law.expect (fun p => f (p.map Subtype.val)) =
      (actualFlow G red blue P x).kill v * f none +
      ∑ w : V, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v w /
        (actualFlow G red blue P x).capacity v) * f (some w) := by
    simp only [Sampling.Distribution.expect, Fintype.sum_option, Option.map_none, Option.map_some,
      fullFlow_weight_none, fullFlow_weight_some, neighbor_weight_sum]
  rw [hleft]
  have hsplit :
      (∑ a : Row blue, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v a.val /
        (actualFlow G red blue P x).capacity v) * f (some a.val)) +
      (∑ b : FlowBridge.Blue blue, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v b.val /
        (actualFlow G red blue P x).capacity v) * f (some b.val)) =
      ∑ w : V, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v w /
        (actualFlow G red blue P x).capacity v) * f (some w) := by
    convert FlowBridge.sum_partition blue (fun w =>
      (FlowBridge.edgeValue G red blue (realVector G red blue P x) v w /
        (actualFlow G red blue P x).capacity v) * f (some w)) using 1
    congr 1 <;> apply Finset.sum_congr
    all_goals first | (ext a; simp) | (intro a _; rfl)
  rw [← hsplit]
  simp only [Sampling.Distribution.expect, Fintype.sum_sum_type, Fintype.sum_option,
    exits, Sampling.Flow.Exits.step, Sampling.Flow.transition, Sampling.Flow.kill,
    physicalState]
  change (1 - (actualFlow G red blue P x).outflow v / (actualFlow G red blue P x).capacity v) * f none +
    ((∑ a : Row blue, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v a.val /
        (actualFlow G red blue P x).capacity v) * f (some a.val)) +
      (∑ b : FlowBridge.Blue blue, (FlowBridge.edgeValue G red blue (realVector G red blue P x) v b.val /
        (actualFlow G red blue P x).capacity v) * f (some b.val))) = _
  have harc (a : Row blue) : (actualFlow G red blue P x).arc v a =
      FlowBridge.edgeValue G red blue (realVector G red blue P x) v a.val := rfl
  simp only [harc]
  ring

/-- Exact distribution identity required by the token trajectory coupling. -/
theorem fullFlow_idLaw (x : Variable G red blue → Index P.n) (v : Row blue) :
    LocalFlow.idLaw (NetworkProgram.Program.view G v.val) (fullFlow G red blue P x v.val) =
      ((exits G red blue P x).step v).map (physicalState blue) := by
  apply LocalRandomness.distribution_eq_of_expect
  intro f
  simp only [LocalFlow.idLaw, Sampling.Distribution.expect_map]
  exact fullFlow_law_expect G red blue P x v f

theorem realVector_optimizer (hH : 0 < H) :
    realVector G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) =
      fun j => (ComputableSteps.optimize P H j : ℝ) := by
  funext j
  unfold realVector
  rw [value_index_optimizer G red blue P H hH]

/-- Complete optimizer-to-sampler leaf, including both metadata exchanges. -/
theorem implemented
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (hc : P.c = costQ G red blue H) (hd : Disjoint red blue) (hH : 0 < H)
    (choices : (program V P.n H).Choices) :
    (program V P.n H).eval G (NodeOptimizerSetup.initial G red blue P r H hr hrn) choices =
        fullFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) ∧
      ((program V P.n H).transcript G (NodeOptimizerSetup.initial G red blue P r H hr hrn) choices).length ≤
        Parameters.optimizerRounds P.n H ∧
      ∀ message ∈ (program V P.n H).transcript G (NodeOptimizerSetup.initial G red blue P r H hr hrn) choices,
        message.1 ≤ 111 * Nat.clog 2 P.n := by
  refine ⟨program_eval G red blue P r H hr hrn hA hU hc hd choices, ?_, ?_⟩
  · rw [NetworkProgram.Program.transcript_length]
    exact program_round_bound V P.large hH
  · intro message hmem
    exact (NetworkProgram.Program.transcript_bits G (program V P.n H)
      (NodeOptimizerSetup.initial G red blue P r H hr hrn) choices message hmem).trans
      (program_bit_bound V P.large)

end Congest.NodeFlow

namespace Congest.NodeFlow

open NodeOptimizer NodeOptimizerRefinement
open NetworkMatrix ComputableGraph ComputableSteps ComputableProtocol
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (red blue : Set V) (P : NetProblem G red blue)

/-- Under the canonical finite enumeration used in the probability analysis,
the locally constructed exit record is exactly `FlowBridge.exits`. -/
theorem fullFlow_idLaw_bridge (x : Variable G red blue → Index P.n) (v : Row blue) :
    LocalFlow.idLaw (NetworkProgram.Program.view G v.val) (fullFlow G red blue P x v.val) =
      ((FlowBridge.exits G red blue (realVector G red blue P x)
        (realVector_nonneg G red blue P x)).step v).map (physicalState blue) :=
  fullFlow_idLaw G red blue P x v

theorem bridge_step_congr (f g : Variable G red blue → ℝ) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hfg : f = g) (v : Row blue) :
    (FlowBridge.exits G red blue f hf).step v = (FlowBridge.exits G red blue g hg).step v := by
  subst g
  rfl

theorem fullFlow_idLaw_optimizer (H : ℕ) (hH : 0 < H) (v : Row blue) :
    LocalFlow.idLaw (NetworkProgram.Program.view G v.val)
      (fullFlow G red blue P (fun j => index P.n (ComputableSteps.optimize P H j)) v.val) =
      ((FlowBridge.exits G red blue (fun j => (ComputableSteps.optimize P H j : ℝ))
        (fun j => by
          change 0 ≤ (ComputableSteps.optimize P H j : ℝ)
          exact_mod_cast (ComputableSteps.optimize_feasible P H hH j).1)).step v).map
          (physicalState blue) := by
  have h := fullFlow_idLaw_bridge G red blue P
    (fun j => index P.n (ComputableSteps.optimize P H j)) v
  apply h.trans
  apply congrArg (fun μ : Sampling.Distribution (Sampling.Flow.Exits.State (Row blue) (FlowBridge.Blue blue)) =>
    μ.map (physicalState blue))
  exact bridge_step_congr G red blue _ _ _ _ (realVector_optimizer G red blue P H hH) v

end
end Congest.NodeFlow
