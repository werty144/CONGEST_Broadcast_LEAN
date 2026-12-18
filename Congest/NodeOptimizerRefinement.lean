import Congest.NodeOptimizer

/-! Refinement of the uniform per-node programs to the certified optimizer. -/

namespace Congest.NodeOptimizerRefinement

open Finset
open NetworkMatrix ComputableGraph ComputableSteps ComputableLocality ComputableProtocol
open UniformProtocol NodeOptimizer LocalRecipes


universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]
variable (P : NetProblem G red blue) (r H : ℕ) (hr : 0 < r) (hrn : r ≤ P.n)

def contextFrom (v : V) : Context P.n (NetworkProgram.Port (NetworkProgram.Program.view G v)) where
  r := r
  H := H
  n_pos := P.n_pos
  r_pos := hr
  r_le_n := hrn
  blue := decide (v ∈ blue)
  red := decide (v ∈ red)
  neighborBlue p := decide (p.val ∈ blue)

def portArc (v : V) (hv : v ∉ blue) (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) : Arc G blue :=
  ⟨(v, p.val), NetworkProgram.Program.port_adj G v p, hv⟩

def ownedArcIndex (x : Variable G red blue → XIndex P) (v : V)
    (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) : XIndex P :=
  if hv : v ∉ blue then x (.inl (portArc G blue v hv p)) else 0

def ownedInjectionIndex (x : Variable G red blue → XIndex P) (v : V) : XIndex P :=
  if hv : v ∈ red then x (.inr ⟨v, hv⟩) else 0

def ownedDualIndex (y : Row blue → YIndex P) (v : V) : YIndex P :=
  if hv : v ∉ blue then y ⟨v, hv⟩ else zeroPotential P.n

def ownedArcSum (s : Variable G red blue → ℚ) (v : V)
    (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) : ℚ :=
  if hv : v ∉ blue then s (.inl (portArc G blue v hv p)) else 0

def ownedInjectionSum (s : Variable G red blue → ℚ) (v : V) : ℚ :=
  if hv : v ∈ red then s (.inr ⟨v, hv⟩) else 0

/-- Canonical product of local memories representing the three mathematical
grid states. Only owned coordinates are stored at each vertex. -/
def assemble (base query current : EncodedState P) (s : Variable G red blue → ℚ) :
    NetworkProgram.Program.Global G (NodeState V P.n) := fun v =>
  { context := contextFrom G red blue P r H hr hrn v
    baseX := ownedArcIndex G red blue P base.x v
    queryX := ownedArcIndex G red blue P query.x v
    currentX := ownedArcIndex G red blue P current.x v
    baseInjection := ownedInjectionIndex G red blue P base.x v
    queryInjection := ownedInjectionIndex G red blue P query.x v
    currentInjection := ownedInjectionIndex G red blue P current.x v
    baseY := ownedDualIndex G red blue P base.y v
    queryY := ownedDualIndex G red blue P query.y v
    currentY := ownedDualIndex G red blue P current.y v
    sumX := ownedArcSum G red blue s v
    sumInjection := ownedInjectionSum G red blue s v }

theorem sendDual_assemble (base query current : EncodedState P) (s : Variable G red blue → ℚ) (v : V) :
    optionTriple (sendDual (assemble G red blue P r H hr hrn base query current s v)) =
      ownTriple G red blue P base query current.y v := by
  by_cases hv : v ∈ blue <;>
    simp [sendDual, assemble, contextFrom, ownedDualIndex, ownTriple, ownY, optionTriple, hv]

theorem sendPrimal_assemble (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (v : V) (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) :
    optionTriple (sendPrimal (assemble G red blue P r H hr hrn base query current s v) p) =
      sendXTriple G red blue P base query current.x ⟨(v, p.val), NetworkProgram.Program.port_adj G v p⟩ := by
  by_cases hv : v ∈ blue <;>
    simp [sendPrimal, assemble, contextFrom, ownedArcIndex, sendXTriple, sendX, optionTriple, hv, portArc]

theorem dualInbox_assemble (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (v : V) (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) :
    optionTriple ((NetworkProgram.Program.inbox G (dualRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) v p).map ULift.down) =
      exchange G (sendYTriple G red blue P base query current.y) v (NetworkProgram.Program.portEquivNeighbor G v p) := by
  change optionTriple (((sendDual (assemble G red blue P r H hr hrn base query current s p.val)).map
    ULift.up).map ULift.down) = _
  simp only [Option.map_map, Function.comp_def, Option.map_id']
  rw [sendDual_assemble]
  rfl

theorem primalInbox_assemble (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (v : V) (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) :
    optionTriple ((NetworkProgram.Program.inbox G (primalRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) v p).map ULift.down) =
      exchange G (sendXTriple G red blue P base query current.x) v (NetworkProgram.Program.portEquivNeighbor G v p) := by
  change optionTriple (((sendPrimal (assemble G red blue P r H hr hrn base query current s p.val)
    (NetworkProgram.Program.reversePort G v p)).map ULift.up).map ULift.down) = _
  simp only [Option.map_map, Function.comp_def, Option.map_id']
  rw [sendPrimal_assemble]
  rfl

theorem receiveDual_arc
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H)
    (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (v : V) (hv : v ∉ blue) (p : NetworkProgram.Port (NetworkProgram.Program.view G v)) :
    (NetworkProgram.Program.roundEval G (dualRound V P.n) (assemble G red blue P r H hr hrn base query current s) v).currentX p =
      uniformStageX G red blue P base query current.y (.inl (portArc G blue v hv p)) := by
  change (receiveDual (assemble G red blue P r H hr hrn base query current s v)
    (fun p => (NetworkProgram.Program.inbox G (dualRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) v p).map ULift.down)).currentX p = _
  have hb : (assemble G red blue P r H hr hrn base query current s v).context.blue = false := by
    simp [assemble, contextFrom, hv]
  rw [receiveDual]
  simp only [hb, Bool.false_eq_true, if_false]
  rw [dualInbox_assemble, sendDual_assemble]
  simp only [assemble, contextFrom, ownedArcIndex, hv, uniformStageX, portArc,
    hU, upperQ, hc, costQ]
  rfl

theorem receiveDual_injection
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H)
    (hd : Disjoint red blue) (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (a : Injection red) :
    (NetworkProgram.Program.roundEval G (dualRound V P.n) (assemble G red blue P r H hr hrn base query current s) a.val).currentInjection =
      uniformStageX G red blue P base query current.y (.inr a) := by
  have ha : a.val ∉ blue := Set.disjoint_left.mp hd a.property
  change (receiveDual (assemble G red blue P r H hr hrn base query current s a.val)
    (fun p => (NetworkProgram.Program.inbox G (dualRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) a.val p).map ULift.down)).currentInjection = _
  have hb : (assemble G red blue P r H hr hrn base query current s a.val).context.blue = false := by
    simp [assemble, contextFrom, ha]
  have hd' : (assemble G red blue P r H hr hrn base query current s a.val).context.red = true := by
    simp [assemble, contextFrom, a.property]
  rw [receiveDual]
  simp only [hb, hd', Bool.false_eq_true, if_false, if_true]
  rw [sendDual_assemble]
  simp only [assemble, contextFrom, ownedInjectionIndex, a.property, ↓reduceDIte,
    uniformStageX, hU, upperQ, hc, costQ]

theorem dualMessageRecipe_reindex {O I O' I' : Type*}
    [Fintype O] [Fintype I] [Fintype O'] [Fintype I']
    (eo : O ≃ O') (ei : I ≃ I') (n r : ℕ) (y : YI n)
    (out : O' → Triple (XI n)) (inc : I' → Triple (Option (XI n)))
    (inj : Option (Triple (XI n))) :
    dualMessageRecipe n r y (fun p => out (eo p)) (fun p => inc (ei p)) inj =
      dualMessageRecipe n r y out inc inj := by
  apply Fin.ext
  simp only [dualMessageRecipe, dualRecipe]
  rw [eo.sum_comp (fun p => primalValue n 4 (out p).1),
    eo.sum_comp (fun p => primalValue n 4 (out p).2.1),
    eo.sum_comp (fun p => primalValue n 4 (out p).2.2),
    ei.sum_comp (fun p => (inc p).1.elim 0 (primalValue n 4)),
    ei.sum_comp (fun p => (inc p).2.1.elim 0 (primalValue n 4)),
    ei.sum_comp (fun p => (inc p).2.2.elim 0 (primalValue n 4))]

def incomingPortEquiv (v : V) (hv : v ∉ blue) :
    IncomingPort (contextFrom G red blue P r H hr hrn v) ≃ IncomingNeighbor G blue ⟨v, hv⟩ where
  toFun p := ⟨NetworkProgram.Program.portEquivNeighbor G v p.val, by
    simpa only [contextFrom, decide_eq_false_iff_not] using p.property⟩
  invFun p := ⟨(NetworkProgram.Program.portEquivNeighbor G v).symm p.val, by
    simpa only [contextFrom, NetworkProgram.Program.portEquivNeighbor, decide_eq_false_iff_not]
      using p.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; rfl

theorem receivePrimal_dual (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (v : V) (hv : v ∉ blue) :
    (NetworkProgram.Program.roundEval G (primalRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) v).currentY =
      uniformStageY G red blue P r base query current.x ⟨v, hv⟩ := by
  have hb : (assemble G red blue P r H hr hrn base query current s v).context.blue = false := by
    simp [assemble, contextFrom, hv]
  change (receivePrimal (assemble G red blue P r H hr hrn base query current s v)
    (fun p => (NetworkProgram.Program.inbox G (primalRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) v p).map ULift.down)).currentY = _
  rw [receivePrimal]
  simp only [hb, Bool.false_eq_true, if_false]
  simp_rw [primalInbox_assemble]
  have hinj : (if (assemble G red blue P r H hr hrn base query current s v).context.red then
      some ((assemble G red blue P r H hr hrn base query current s v).baseInjection,
        (assemble G red blue P r H hr hrn base query current s v).queryInjection,
        (assemble G red blue P r H hr hrn base query current s v).currentInjection) else none) =
      ownInjection G red blue P base query current.x ⟨v, hv⟩ := by
    by_cases hv' : v ∈ red <;> simp [assemble, contextFrom, ownedInjectionIndex, ownInjection, hv']
  rw [hinj]
  change dualMessageRecipe P.n r (ownedDualIndex G red blue P base.y v)
      (fun p => (ownedArcIndex G red blue P base.x v p,
        ownedArcIndex G red blue P query.x v p, ownedArcIndex G red blue P current.x v p))
      (fun p : IncomingPort (contextFrom G red blue P r H hr hrn v) =>
        exchange G (sendXTriple G red blue P base query current.x) v
          (NetworkProgram.Program.portEquivNeighbor G v p.val))
      (ownInjection G red blue P base query current.x ⟨v, hv⟩) = _
  simp only [ownedDualIndex, ownedArcIndex, hv]
  exact dualMessageRecipe_reindex (NetworkProgram.Program.portEquivNeighbor G v)
    (incomingPortEquiv G red blue P r H hr hrn v hv) P.n r (base.y ⟨v, hv⟩)
    (fun u => (base.x (.inl (outgoing G blue ⟨v, hv⟩ u)),
      query.x (.inl (outgoing G blue ⟨v, hv⟩ u)), current.x (.inl (outgoing G blue ⟨v, hv⟩ u))))
    (fun u => exchange G (sendXTriple G red blue P base query current.x) v u.val)
    (ownInjection G red blue P base query current.x ⟨v, hv⟩)

theorem dualRound_assemble
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (base query current : EncodedState P) (s : Variable G red blue → ℚ) :
    NetworkProgram.Program.roundEval G (dualRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) =
      assemble G red blue P r H hr hrn base query
        ⟨uniformStageX G red blue P base query current.y, current.y⟩ s := by
  funext v
  apply Frame.ext
  all_goals try { simp only [NetworkProgram.Program.roundEval, dualRound, receiveDual]; split <;> rfl }
  · funext p
    by_cases hv : v ∈ blue
    · simp [NetworkProgram.Program.roundEval, dualRound, receiveDual, assemble, contextFrom,
        ownedArcIndex, hv]
    · simpa only [assemble, ownedArcIndex, hv, ↓reduceDIte] using
        receiveDual_arc G red blue P r H hr hrn hU hc base query current s v hv p
  · by_cases hv : v ∈ red
    · simpa only [assemble, ownedInjectionIndex, hv, ↓reduceDIte] using
        receiveDual_injection G red blue P r H hr hrn hU hc hd base query current s ⟨v, hv⟩
    · by_cases hb : v ∈ blue <;>
        simp [NetworkProgram.Program.roundEval, dualRound, receiveDual, assemble, contextFrom,
          ownedInjectionIndex, hv, hb]

theorem primalRound_assemble
    (base query current : EncodedState P) (s : Variable G red blue → ℚ) :
    NetworkProgram.Program.roundEval G (primalRound V P.n)
      (assemble G red blue P r H hr hrn base query current s) =
      assemble G red blue P r H hr hrn base query
        ⟨current.x, uniformStageY G red blue P r base query current.x⟩ s := by
  funext v
  apply Frame.ext
  all_goals try { simp only [NetworkProgram.Program.roundEval, primalRound, receivePrimal]; split <;> rfl }
  by_cases hv : v ∈ blue
  · simp [NetworkProgram.Program.roundEval, primalRound, receivePrimal, assemble, contextFrom,
      ownedDualIndex, hv]
  · simpa only [assemble, ownedDualIndex, hv, ↓reduceDIte] using
      receivePrimal_dual G red blue P r H hr hrn base query current s v hv

theorem alternation_eval
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (choices : (alternationProgram V P.n).Choices) :
    NetworkProgram.Program.eval G (alternationProgram V P.n)
      (assemble G red blue P r H hr hrn base query current s) choices =
      assemble G red blue P r H hr hrn base query
        (uniformAlternation G red blue P r base query current.y) s := by
  simp only [alternationProgram, NetworkProgram.Program.eval_seq, NetworkProgram.Program.eval_exchange]
  rw [dualRound_assemble G red blue P r H hr hrn hU hc hd, primalRound_assemble]
  rfl

def stepPrefix (base query : EncodedState P) (x : Variable G red blue → XIndex P) : ℕ → EncodedState P
  | 0 => ⟨x, fun _ => zeroY P⟩
  | t + 1 => uniformAlternation G red blue P r base query (uniformIterates G red blue P r base query t)

theorem stepPrefix_y (base query : EncodedState P) (x : Variable G red blue → XIndex P) (t : ℕ) :
    (stepPrefix G red blue P r base query x t).y = uniformIterates G red blue P r base query t := by
  cases t <;> rfl

theorem alternations_eval
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (base query : EncodedState P) (x : Variable G red blue → XIndex P) (s : Variable G red blue → ℚ) :
    ∀ t (choices : ((alternationProgram V P.n).iterate t).Choices),
    NetworkProgram.Program.eval G ((alternationProgram V P.n).iterate t)
      (assemble G red blue P r H hr hrn base query ⟨x, fun _ => zeroY P⟩ s) choices =
      assemble G red blue P r H hr hrn base query (stepPrefix G red blue P r base query x t) s := by
  intro t
  induction t with
  | zero => intro choices; rfl
  | succ t ih =>
    intro choices
    rw [NetworkProgram.Program.eval_iterate_succ, ih,
      alternation_eval G red blue P r H hr hrn hU hc hd, stepPrefix_y]
    rfl

theorem step_eval
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (base query : EncodedState P) (x : Variable G red blue → XIndex P) (s : Variable G red blue → ℚ)
    (choices : (stepProgram V P.n).Choices) :
    NetworkProgram.Program.eval G (stepProgram V P.n)
      (assemble G red blue P r H hr hrn base query ⟨x, fun _ => zeroY P⟩ s) choices =
      assemble G red blue P r H hr hrn base query (uniformStep G red blue P r base query) s := by
  exact alternations_eval G red blue P r H hr hrn hU hc hd base query x s
    (Parameters.alternations P.n) choices

theorem beginOuter_assemble
    (base query current : EncodedState P) (s : Variable G red blue → ℚ) :
    (fun v => beginOuter (assemble G red blue P r H hr hrn base query current s v)) =
      assemble G red blue P r H hr hrn current current ⟨current.x, fun _ => zeroY P⟩ s := by
  funext v
  apply Frame.ext <;> try rfl
  simp [beginOuter, assemble, ownedDualIndex, zeroY, zeroPotential]

theorem midpoint_assemble
    (hU : P.U = upperQ G red blue r) (hd : Disjoint red blue)
    (base query current : EncodedState P) (s : Variable G red blue → ℚ) :
    (fun v => midpoint (assemble G red blue P r H hr hrn base query current s v)) =
      assemble G red blue P r H hr hrn base current ⟨current.x, fun _ => zeroY P⟩
        (fun j => s j + decodeX P current.x j) := by
  funext v
  by_cases hv : v ∈ blue
  · have hr' : v ∉ red := fun h => Set.disjoint_left.mp hd h hv
    simp only [NodeOptimizer.midpoint, assemble, contextFrom, hv, decide_true, if_true,
      ownedInjectionIndex, ownedDualIndex, ownedInjectionSum, hr', ↓reduceDIte, not_true_eq_false]
    apply Frame.ext <;> try rfl
    · funext p; simp [ownedArcIndex, hv]
    · funext p; simp [ownedArcSum, hv]
  · have hb : (assemble G red blue P r H hr hrn base query current s v).context.blue = false := by
      simp [assemble, contextFrom, hv]
    rw [NodeOptimizer.midpoint]
    simp only [hb, Bool.false_eq_true, if_false]
    apply Frame.ext <;> try rfl
    · simp [assemble, ownedDualIndex, zeroY, zeroPotential]
    · funext p
      simp [assemble, ownedArcSum, ownedArcIndex, hv, decodeX_arc G red blue P r hU]
    · by_cases hr' : v ∈ red
      · simp [assemble, contextFrom, ownedInjectionSum, ownedInjectionIndex, hr',
          decodeX_injection G red blue P r hU]
      · simp [assemble, contextFrom, ownedInjectionSum, ownedInjectionIndex, hr']

theorem outer_eval
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (base query current : EncodedState P) (s : Variable G red blue → ℚ)
    (choices : (outerProgram V P.n).Choices) :
    NetworkProgram.Program.eval G (outerProgram V P.n)
      (assemble G red blue P r H hr hrn base query current s) choices =
      assemble G red blue P r H hr hrn current (uniformStep G red blue P r current current)
        (uniformStep G red blue P r current (uniformStep G red blue P r current current))
        (fun j => s j + decodeX P (uniformStep G red blue P r current current).x j) := by
  simp only [outerProgram, NetworkProgram.Program.eval_seq, NetworkProgram.Program.eval_local]
  rw [beginOuter_assemble, step_eval G red blue P r H hr hrn hU hc hd,
    midpoint_assemble G red blue P r H hr hrn hU hd, step_eval G red blue P r H hr hrn hU hc hd]

def accumulated (t : ℕ) (j : Variable G red blue) : ℚ :=
  ∑ k ∈ range t, decodeX P (uniformHalf G red blue P r k).x j

def memoryBase : ℕ → EncodedState P
  | 0 => initial P
  | t + 1 => uniformFull G red blue P r t

def memoryQuery : ℕ → EncodedState P
  | 0 => initial P
  | t + 1 => uniformHalf G red blue P r t

def outerMemory (t : ℕ) : NetworkProgram.Program.Global G (NodeState V P.n) :=
  assemble G red blue P r H hr hrn (memoryBase G red blue P r t) (memoryQuery G red blue P r t)
    (uniformFull G red blue P r t) (accumulated G red blue P r t)

theorem outerMemory_zero :
    outerMemory G red blue P r H hr hrn 0 =
      fun v => initialFrame (contextFrom G red blue P r H hr hrn v) := by
  funext v
  simp only [outerMemory, memoryBase, memoryQuery, uniformFull]
  apply Frame.ext <;> try rfl
  all_goals simp [assemble, initialFrame, initial, ownedInjectionIndex, ownedDualIndex,
    ownedInjectionSum, zeroY, zeroPotential, accumulated]
  all_goals funext p; simp [ownedArcIndex, ownedArcSum, accumulated]

theorem outerMemory_succ
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (t : ℕ) (choices : (outerProgram V P.n).Choices) :
    NetworkProgram.Program.eval G (outerProgram V P.n)
      (outerMemory G red blue P r H hr hrn t) choices =
      outerMemory G red blue P r H hr hrn (t + 1) := by
  unfold outerMemory
  rw [outer_eval G red blue P r H hr hrn hU hc hd]
  simp only [memoryBase, memoryQuery, uniformFull, uniformHalf]
  congr 1
  funext j
  simp only [accumulated, sum_range_succ, uniformHalf]

theorem outerIterations_eval
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue) :
    ∀ t (choices : ((outerProgram V P.n).iterate t).Choices),
    NetworkProgram.Program.eval G ((outerProgram V P.n).iterate t)
      (fun v => initialFrame (contextFrom G red blue P r H hr hrn v)) choices =
      outerMemory G red blue P r H hr hrn t := by
  intro t
  induction t with
  | zero => intro choices; exact (outerMemory_zero G red blue P r H hr hrn).symm
  | succ t ih =>
    intro choices
    rw [NetworkProgram.Program.eval_iterate_succ, ih,
      outerMemory_succ G red blue P r H hr hrn hU hc hd]

theorem optimizer_eval
    (hU : P.U = upperQ G red blue r) (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (choices : (optimizerProgram V P.n H).Choices) :
    NetworkProgram.Program.eval G (optimizerProgram V P.n H)
      (fun v => initialFrame (contextFrom G red blue P r H hr hrn v)) choices =
      outerMemory G red blue P r H hr hrn (Parameters.iterations P.n H) :=
  outerIterations_eval G red blue P r H hr hrn hU hc hd _ choices

/-- Observation of the owned rational output at its actual tail or injection
owner. This only assembles the already computed local outputs for the proof. -/
def outputAt (state : NetworkProgram.Program.Global G (NodeState V P.n)) (N : ℕ) :
    Variable G red blue → ℚ
  | .inl e => arcOutput (state e.val.1) N
      ⟨e.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property.1⟩⟩
  | .inr a => injectionOutput (state a.val) N

theorem outerMemory_output :
    outputAt G red blue P (outerMemory G red blue P r H hr hrn (Parameters.iterations P.n H))
      (Parameters.iterations P.n H) = uniformOutput G red blue P r H := by
  funext j
  cases j with
  | inl e =>
    simp [outputAt, arcOutput, outerMemory, assemble, ownedArcSum, e.property.2, accumulated,
      uniformOutput, EncodedState.decode, portArc]
  | inr a =>
    simp [outputAt, injectionOutput, outerMemory, assemble, ownedInjectionSum, a.property, accumulated,
      uniformOutput, EncodedState.decode]

/-- The fixed node-local NetworkProgram computes exactly the certified
rational optimizer, for every (irrelevant deterministic) choice tree. -/
theorem optimizer_output
    (hA : P.A = matrixQ G red blue) (hU : P.U = upperQ G red blue r)
    (hc : P.c = costQ G red blue H) (hd : Disjoint red blue)
    (choices : (optimizerProgram V P.n H).Choices) :
    outputAt G red blue P
      (NetworkProgram.Program.eval G (optimizerProgram V P.n H)
        (fun v => initialFrame (contextFrom G red blue P r H hr hrn v)) choices)
      (Parameters.iterations P.n H) = ComputableSteps.optimize P H := by
  rw [optimizer_eval G red blue P r H hr hrn hU hc hd, outerMemory_output,
    uniformOutput_eq G red blue P r H hA hU]

end Congest.NodeOptimizerRefinement
