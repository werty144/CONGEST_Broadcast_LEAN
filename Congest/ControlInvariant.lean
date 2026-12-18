import Congest.ControlProbability
import Congest.CompletionTimeline
import Congest.FocusProbability
import Congest.NetworkRefinement

/-!
Positive executions of the actual guarded controller preserve core
invariants, synchronized halt flags, and completed payloads. The active
choice tree is decoded into the actual attempted body, including padding.
-/

namespace Congest.ControlInvariant

open NetworkProgram NetworkProgram.Program ControlLoop Sampling

universe u
variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {Core : View Id → Type u}

theorem guarded_weight_active {S T : View Id → Type u} (program : Program Id S T)
    (state : Global G S) (choices : (guarded program).Choices) :
    ((guarded program).law G (fun v => (false,state v))).weight choices =
      (program.law G state).weight (unguardChoices program choices) := by
  induction program with
  | «local» update => rfl
  | exchange Message bits encode round => rfl
  | draw Coin finite random => rfl
  | seq first second ihfirst ihsecond =>
      change ((guarded first).law G (fun v => (false,state v))).weight choices.1 *
        ((guarded second).law G ((guarded first).eval G (fun v => (false,state v)) choices.1)).weight choices.2 =
        (first.law G state).weight (unguardChoices first choices.1) *
          (second.law G (first.eval G state (unguardChoices first choices.1))).weight
            (unguardChoices second choices.2)
      rw [ihfirst,eval_guarded_active,ihsecond]

theorem freeze_weight_active {S : View Id → Type u} (program : Program Id S S)
    (state : Global G S) (choices : (freeze program).Choices) :
    ((freeze program).law G (fun v => (false,state v))).weight choices =
      (program.law G state).weight (unfreezeChoices program choices) := by
  simp only [freeze,FocusProbability.focus_weight]
  exact guarded_weight_active G program state _

def executeChoices (body : Program Id Core Core) (choices : (execute body).Choices) : body.Choices :=
  unfreezeChoices body (unframeChoices (Memory Core) (freeze body) choices.2.1)

theorem eval_execute_active (body : Program Id Core Core)
    (state : Global G (Memory Core)) (hactive : ∀ v, (state v).halted = false)
    (choices : (execute body).Choices) :
    (execute body).eval G state choices = fun v =>
      {state v with core := body.eval G (fun v => (state v).core) (executeChoices body choices) v} := by
  simp only [execute,eval_focus]
  have hin : (fun v => ((state v).halted,(state v).core)) = fun v => (false,(state v).core) := by
    funext v
    rw [hactive]
  rw [hin,eval_freeze_active]
  rfl

theorem execute_positive_active (body : Program Id Core Core)
    (state : Global G (Memory Core)) (hactive : ∀ v, (state v).halted = false)
    (choices : (execute body).Choices)
    (hpositive : 0 < ((execute body).law G state).weight choices) :
    0 < (body.law G (fun v => (state v).core)).weight (executeChoices body choices) := by
  simp only [execute,FocusProbability.focus_weight] at hpositive
  have hin : (fun v => ((state v).halted,(state v).core)) = fun v => (false,(state v).core) := by
    funext v
    rw [hactive]
  rw [hin,freeze_weight_active] at hpositive
  exact hpositive

def bodyChoices (body : Program Id Core Core) (success : ∀ view, Core view → Bool) (charge : ℕ)
    (choices : (attempt body success charge).Choices) : body.Choices :=
  (executeChoices (padded body charge) choices.1).1

theorem eval_attempt_active (body : Program Id Core Core) (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Global G (Memory Core)) (hactive : ∀ v, (state v).halted = false)
    (choices : (attempt body success charge).Choices) :
    (attempt body success charge).eval G state choices = fun v =>
      { core := body.eval G (fun v => (state v).core) (bodyChoices body success charge choices) v
        halted := success (view G v) (body.eval G (fun v => (state v).core) (bodyChoices body success charge choices) v)
        elapsed := (state v).elapsed+charge
        attempts := (state v).attempts+1 } := by
  simp only [attempt,eval_seq,eval_execute_active G _ state hactive,finish,eval_local]
  simp only [padded,eval_seq,eval_idle,hactive,Bool.false_eq_true,if_false,bodyChoices]

theorem attempt_positive_active (body : Program Id Core Core) (success : ∀ view, Core view → Bool) (charge : ℕ)
    (state : Global G (Memory Core)) (hactive : ∀ v, (state v).halted = false)
    (choices : (attempt body success charge).Choices)
    (hpositive : 0 < ((attempt body success charge).law G state).weight choices) :
    0 < (body.law G (fun v => (state v).core)).weight (bodyChoices body success charge choices) := by
  have he := (positive_seq G (execute (padded body charge)) (finish success charge) state choices hpositive).1
  have hp := execute_positive_active G (padded body charge) state hactive choices.1 he
  exact (positive_seq G body (idle Core (charge-body.rounds)) (fun v => (state v).core)
    (executeChoices (padded body charge) choices.1) hp).1

variable (source : Id) (Inv Ready : Global G Core → Prop)

def Valid (state : Global G (Memory Core)) : Prop :=
  ControlProbability.Common G state ∧ Inv (fun v => (state v).core) ∧
    ((state source).halted = true → Ready (fun v => (state v).core))

def BodyContract (body : Program Id Core Core) (success : ∀ view, Core view → Bool) : Prop :=
  ∀ state, Inv state → ∀ choices, 0 < (body.law G state).weight choices →
    Inv (body.eval G state choices) ∧
    (∀ v, success (view G v) (body.eval G state choices v) =
      success (view G source) (body.eval G state choices source)) ∧
    (success (view G source) (body.eval G state choices source) = true → Ready (body.eval G state choices))

theorem attempt_preserves (body : Program Id Core Core) (success : ∀ view, Core view → Bool) (charge : ℕ)
    (hbody : BodyContract G source Inv Ready body success)
    (state : Global G (Memory Core)) (hvalid : Valid G source Inv Ready state)
    (choices : (attempt body success charge).Choices)
    (hpositive : 0 < ((attempt body success charge).law G state).weight choices) :
    Valid G source Inv Ready ((attempt body success charge).eval G state choices) := by
  cases hs : (state source).halted with
  | false =>
      have hactive : ∀ v, (state v).halted = false := fun v => (hvalid.1 v source).trans hs
      have hp := attempt_positive_active G body success charge state hactive choices hpositive
      have hb := hbody (fun v => (state v).core) hvalid.2.1 (bodyChoices body success charge choices) hp
      rw [eval_attempt_active G body success charge state hactive]
      refine ⟨?_,hb.1,hb.2.2⟩
      intro u v
      exact (hb.2.1 u).trans (hb.2.1 v).symm
  | true =>
      have hhalted : ∀ v, (state v).halted = true := fun v => (hvalid.1 v source).trans hs
      rwa [eval_attempt_halted G body success charge state hhalted]

theorem loop_preserves (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (count : ℕ)
    (hbodies : ∀ t < count, BodyContract G source Inv Ready (bodies t) success)
    (state : Global G (Memory Core)) (hvalid : Valid G source Inv Ready state)
    (choices : (loop bodies success charge count).Choices)
    (hpositive : 0 < ((loop bodies success charge count).law G state).weight choices) :
    Valid G source Inv Ready ((loop bodies success charge count).eval G state choices) := by
  induction count with
  | zero => exact hvalid
  | succ count ih =>
      have hp := positive_seq G (loop bodies success charge count)
        (attempt (bodies count) success (charge count)) state choices hpositive
      have hv := ih (fun t ht => hbodies t (by omega)) choices.1 hp.1
      exact attempt_preserves G source Inv Ready (bodies count) success (charge count)
        (hbodies count (by omega)) _ hv choices.2 hp.2

/-- A final deterministic fallback (or any body guaranteed to report
success) makes the actual source halt, even if an earlier attempt failed. -/
theorem attempt_halts (body : Program Id Core Core) (success : ∀ view, Core view → Bool) (charge : ℕ)
    (halways : ∀ state, Inv state → ∀ choices, 0 < (body.law G state).weight choices →
      success (view G source) (body.eval G state choices source) = true)
    (state : Global G (Memory Core)) (hvalid : Valid G source Inv Ready state)
    (choices : (attempt body success charge).Choices)
    (hpositive : 0 < ((attempt body success charge).law G state).weight choices) :
    ((attempt body success charge).eval G state choices source).halted = true := by
  cases hs : (state source).halted with
  | false =>
      have hactive : ∀ v, (state v).halted = false := fun v => (hvalid.1 v source).trans hs
      rw [eval_attempt_active G body success charge state hactive]
      exact halways _ hvalid.2.1 _ (attempt_positive_active G body success charge state hactive choices hpositive)
  | true =>
      rw [eval_attempt_halted_at G body success charge state source hs]
      exact hs

theorem loop_final_halted (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (last : ℕ)
    (hbodies : ∀ t < last, BodyContract G source Inv Ready (bodies t) success)
    (hlast : ∀ state, Inv state → ∀ choices, 0 < ((bodies last).law G state).weight choices →
      success (view G source) ((bodies last).eval G state choices source) = true)
    (state : Global G (Memory Core)) (hvalid : Valid G source Inv Ready state)
    (choices : (loop bodies success charge (last+1)).Choices)
    (hpositive : 0 < ((loop bodies success charge (last+1)).law G state).weight choices) :
    ((loop bodies success charge (last+1)).eval G state choices source).halted = true := by
  have hp := positive_seq G (loop bodies success charge last)
    (attempt (bodies last) success (charge last)) state choices hpositive
  exact attempt_halts G source Inv Ready (bodies last) success (charge last) hlast _
    (loop_preserves G source Inv Ready bodies success charge last hbodies state hvalid choices.1 hp.1)
    choices.2 hp.2

theorem boundary_valid (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total : ℕ)
    (hbodies : ∀ t < total, BodyContract G source Inv Ready (bodies t) success)
    (state : Global G (Memory Core)) (hvalid : Valid G source Inv Ready state)
    (choices : (loop bodies success charge total).Choices)
    (hpositive : 0 < ((loop bodies success charge total).law G state).weight choices)
    (stop : ℕ) (hstop : stop ≤ total) :
    Valid G source Inv Ready (CompletionTimeline.boundary bodies success charge G state total choices stop hstop) :=
  loop_preserves G source Inv Ready bodies success charge stop
    (fun t ht => hbodies t (lt_of_lt_of_le ht hstop)) state hvalid
    (CompletionTimeline.prefixChoices bodies success charge total choices stop hstop)
    (CompletionTimeline.prefix_positive bodies success charge G state total choices hpositive stop hstop)

/-- Final bridge from proved body correctness to a real physical completion
prefix of the actual outer program. The prefix uses the original random
choice tree and its length equals the runtime counter used in the tail bound. -/
theorem physical_completion
    (ReadyAt : ∀ node, Core (view G node) → Prop)
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (last : ℕ)
    (hbodies : ∀ t < last+1,
      BodyContract G source Inv (fun state => ∀ node, ReadyAt node (state node)) (bodies t) success)
    (hlast : ∀ state, Inv state → ∀ choices, 0 < ((bodies last).law G state).weight choices →
      success (view G source) ((bodies last).eval G state choices source) = true)
    (hcharge : ∀ t < last+1, (bodies t).rounds ≤ charge t)
    (state : Global G (Memory Core))
    (hvalid : Valid G source Inv (fun state => ∀ node, ReadyAt node (state node)) state)
    (choices : (loop bodies success charge (last+1)).Choices)
    (hpositive : 0 < ((loop bodies success charge (last+1)).law G state).weight choices) :
    ∃ (stop : ℕ) (hstop : stop ≤ last+1) (suffix : List (RoundTranscript G)),
      (∀ node, ReadyAt node
        (CompletionTimeline.boundary bodies success charge G state (last+1) choices stop hstop node).core) ∧
      (loop bodies success charge (last+1)).eval G state choices =
        CompletionTimeline.boundary bodies success charge G state (last+1) choices stop hstop ∧
      (loop bodies success charge (last+1)).transcript G state choices =
        (loop bodies success charge stop).transcript G state
          (CompletionTimeline.prefixChoices bodies success charge (last+1) choices stop hstop) ++ suffix ∧
      ((loop bodies success charge (last+1)).eval G state choices source).elapsed =
        (state source).elapsed +
          ((loop bodies success charge stop).transcript G state
            (CompletionTimeline.prefixChoices bodies success charge (last+1) choices stop hstop)).length := by
  have hfinished := loop_final_halted G source Inv (fun state => ∀ node, ReadyAt node (state node))
    bodies success charge last (fun t ht => hbodies t (by omega)) hlast state hvalid choices hpositive
  have hboundary := boundary_valid G source Inv (fun state => ∀ node, ReadyAt node (state node))
    bodies success charge (last+1) hbodies state hvalid choices hpositive
  obtain ⟨stop,hs,suffix,_hfirst,_hhalted,hready,hstate,htranscript,helapsed⟩ :=
    CompletionTimeline.completion_prefix bodies success charge G state (last+1) choices source ReadyAt
      hcharge hfinished
      (fun stop hs node => (hboundary stop hs).1 node source)
      (fun stop hs node hh => (hboundary stop hs).2.2
        (((hboundary stop hs).1 source node).trans hh) node)
  exact ⟨stop,hs,suffix,hready,hstate,htranscript,helapsed⟩

end Congest.ControlInvariant
