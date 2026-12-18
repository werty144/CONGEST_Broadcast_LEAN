import Congest.LocalTokenRun

/-!
# Ghost-history identification and physical support

The reconstructed request tape is a direct function of the ideal Markov
history. Positive-probability local choices therefore give only physical
edge requests whenever the node's destination distribution is supported on
its actual ports.
-/

namespace Congest.LocalTokenSupport

open NetworkProgram NetworkProgram.Program LocalTokenRandom LocalTokenRefinement LocalTokenRun
open Sampling Finset

noncomputable section
universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

def movement (blue : Id → Bool) (before after : Token → Option Id) : Token → Option (Id × Id) :=
  fun i => match before i with
    | none => none
    | some v => if blue v then none else (after i).map (fun w => (v,w))

def historyTape (blue : Id → Bool) (T : ℕ) (history : Fin (T+1) → Token → Option Id) :
    WalkExecution.Tape Token Id := fun t =>
  if t < T then movement blue (TracePaths.stateAt history t) (TracePaths.stateAt history (t+1))
  else fun _ => none

theorem stepRequest_eq_movement (blue : Id → Bool) (position : Token → Option Id)
    (samples : Id → Token → Option Id) :
    stepRequest blue position samples = movement blue position (LocalTokenRandom.next blue position samples) := by
  funext i
  cases hp : position i with
  | none => simp [stepRequest,movement,hp]
  | some v =>
      rw [show stepRequest blue position samples i =
        (if blue v then none else (samples v i).map (fun w => (v,w))) by simp [stepRequest,hp]]
      simp only [movement,hp]
      rw [next_some blue position samples i v hp]
      cases hb : blue v <;> simp [hb]

theorem stateAt_snoc {S : Type*} (T : ℕ) (past : Fin (T+1) → S) (last : S)
    (t : ℕ) (ht : t ≤ T) :
    TracePaths.stateAt (Fin.snoc past last) t = TracePaths.stateAt past t := by
  rw [TracePaths.at_le _ (show t ≤ T+1 by omega),TracePaths.at_le _ ht]
  exact Fin.snoc_castSucc (n := T+1) (α := fun _ => S) last past ⟨t,Nat.lt_succ_of_le ht⟩

theorem tape_eq_history (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices) :
    tape blue initial B bits encode T choices =
      historyTape blue T (LocalTokenRandom.ghost blue initial B bits encode T choices) := by
  induction T with
  | zero => funext t i; simp [tape,historyTape]
  | succ T ih =>
      funext t
      by_cases ht : t < T
      · rw [tape_prefix blue initial B bits T encode choices t ht,ih choices.1]
        simp only [historyTape,if_pos ht,if_pos (show t < T+1 by omega),LocalTokenRandom.ghost]
        rw [stateAt_snoc T _ _ t (by omega),stateAt_snoc T _ _ (t+1) (by omega)]
      · by_cases heq : t = T
        · subst t
          rw [tape_last]
          simp only [historyTape,if_pos (Nat.lt_succ_self T),LocalTokenRandom.ghost]
          rw [stateAt_snoc T _ _ T le_rfl,TracePaths.at_last,TracePaths.at_last,Fin.snoc_last]
          rw [← reference_position]
          exact stepRequest_eq_movement blue _ _
        · simp only [tape,if_neg ht,if_neg heq,historyTape,if_neg (show ¬t < T+1 by omega)]

namespace Distribution

/-- A positive atom remains positive under any deterministic map. -/
theorem positive_map_atom {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (μ : Sampling.Distribution A) (f : A → B) (a : A) (ha : 0 < μ.weight a) :
    0 < (μ.map f).weight (f a) := by
  have h := μ.weight_le_event_probability (fun x => f x = f a) a rfl
  have heq : μ.expect (fun x => if f x = f a then 1 else 0) = (μ.map f).weight (f a) := by
    rw [← (μ.map f).expect_indicator_eq_weight]
    exact (μ.expect_map f (fun x => if x = f a then 1 else 0)).symm
  rw [heq] at h
  exact ha.trans_le h

theorem positive_independent_coordinate {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : I → Sampling.Distribution A) (state : I → A)
    (h : 0 < (Sampling.Distribution.independent μ).weight state) (i : I) :
    0 < (μ i).weight (state i) := by
  have hn : (μ i).weight (state i) ≠ 0 := by
    intro hz
    have hp : (Sampling.Distribution.independent μ).weight state = 0 :=
      Finset.prod_eq_zero (mem_univ i) hz
    rw [hp] at h
    exact (lt_irrefl _ h)
  exact lt_of_le_of_ne ((μ i).nonneg (state i)) hn.symm

end Distribution

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

/-- Positive actual choices induce positive probability for the complete
ghost history; this is a consequence of the proved exact law equality. -/
theorem ghost_positive (initial : Token → Option Id) (B bits T : ℕ)
    (encode : Token ↪ Fin (2^bits)) (node : Global G (LocalTokenRandom.Frame Id Token))
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hchoices : 0 < ((LocalTokenRandom.run B bits T encode).law G node).weight choices) :
    0 < ((Sampling.Distribution.pure initial).trajectories
      (IndependentTrajectories.jointKernel (fun (_ : Token) => LocalTokenRandom.kernel
        (fun v => (node v).blue) (fun v => (node v).policy))) T).weight
      (LocalTokenRandom.ghost (fun v => (node v).blue) initial B bits encode T choices) := by
  rw [← ghost_law G B bits T encode node initial]
  exact Distribution.positive_map_atom _ _ choices hchoices

/-- Ports support is the only graph-dependent requirement on a local
sampling policy. It is discharged by the flow-to-node-policy bridge. -/
theorem physical_of_positive (initial : Token → Option Id) (B bits T : ℕ)
    (encode : Token ↪ Fin (2^bits)) (node : Global G (LocalTokenRandom.Frame Id Token))
    (hpolicy : ∀ u v, 0 < (node u).policy.weight (some v) → G.Adj u v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hchoices : 0 < ((LocalTokenRandom.run B bits T encode).law G node).weight choices) :
    Physical G (tape (fun v => (node v).blue) initial B bits encode T choices) T := by
  rw [tape_eq_history]
  let history := LocalTokenRandom.ghost (fun v => (node v).blue) initial B bits encode T choices
  have hp := ghost_positive G initial B bits T encode node choices hchoices
  intro t ht i u v hr
  change historyTape (fun v => (node v).blue) T history t i = some (u,v) at hr
  simp only [historyTape,if_pos ht,movement] at hr
  cases hs : TracePaths.stateAt history t i with
  | none => simp [hs] at hr
  | some a =>
      simp only [hs] at hr
      by_cases hb : (node a).blue = true
      · simp [hb] at hr
      · rw [if_neg hb] at hr
        obtain ⟨b,hbnext,hab⟩ := Option.map_eq_some_iff.mp hr
        have hau : a = u := congrArg Prod.fst hab
        have hbv : b = v := congrArg Prod.snd hab
        subst a b
        have hk := Sampling.Distribution.positive_trajectory_transition
          (Sampling.Distribution.pure initial)
          (IndependentTrajectories.jointKernel (fun (_ : Token) => LocalTokenRandom.kernel
            (fun v => (node v).blue) (fun v => (node v).policy))) T history hp ⟨t,ht⟩
        have hcoord := Distribution.positive_independent_coordinate _ _ hk i
        have hbefore : history (⟨t,ht⟩ : Fin T).castSucc i = some u := by
          simpa only [TracePaths.at_le history (Nat.le_of_lt ht)] using hs
        have hafter : history (⟨t,ht⟩ : Fin T).succ i = some v := by
          simpa only [TracePaths.at_le history (Nat.succ_le_of_lt ht)] using hbnext
        apply hpolicy u v
        simpa only [IndependentTrajectories.jointKernel,LocalTokenRandom.kernel,
          hbefore,hafter,if_neg hb] using hcoord

/-- The implemented local check and the independent ideal-history event
agree for every positive-probability execution of the real local program. -/
theorem acceptance_of_positive (initial : Token → Option Id) (B bits T : ℕ)
    (encode : Token ↪ Fin (2^bits)) (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅)
    (hpolicy : ∀ u v, 0 < (node u).policy.weight (some v) → G.Adj u v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hchoices : 0 < ((LocalTokenRandom.run B bits T encode).law G node).weight choices) :
    LocalTokenRun.Accepted G B ((LocalTokenRandom.run B bits T encode).eval G node choices) ↔
      WalkExecution.Good B
        (historyTape (fun v => (node v).blue) T
          (LocalTokenRandom.ghost (fun v => (node v).blue) initial B bits encode T choices)) T := by
  rw [← tape_eq_history]
  exact LocalTokenRun.acceptance G (fun v => (node v).blue) initial B bits T encode node
    hinit hstop (fun _ => rfl) choices
    (physical_of_positive G initial B bits T encode node hpolicy choices hchoices)

theorem accepted_core_of_positive (initial : Token → Option Id) (B bits T : ℕ)
    (encode : Token ↪ Fin (2^bits)) (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅)
    (hpolicy : ∀ u v, 0 < (node u).policy.weight (some v) → G.Adj u v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hchoices : 0 < ((LocalTokenRandom.run B bits T encode).law G node).weight choices)
    (haccepted : LocalTokenRun.Accepted G B ((LocalTokenRandom.run B bits T encode).eval G node choices)) :
    Core (WalkExecution.capped B
      (historyTape (fun v => (node v).blue) T
        (LocalTokenRandom.ghost (fun v => (node v).blue) initial B bits encode T choices)) initial T) T
      (fun v => ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk) := by
  rw [← tape_eq_history]
  exact LocalTokenRun.accepted_core G (fun v => (node v).blue) initial B bits T encode node
    hinit hstop (fun _ => rfl) choices
    (physical_of_positive G initial B bits T encode node hpolicy choices hchoices) haccepted

end
end Congest.LocalTokenSupport
