import Congest.NodeAttempt
import Congest.NodePayloadDelivery
import Mathlib.Logic.Function.Iterate

/-!
# The actual stack of locally installed payload tables

A chain is a proof annotation, not a field of the distributed memory.  Each
node stores only its own list of tables.  Construction prepends a table;
the concrete delivery program consumes those lists in reverse construction
order.  This file proves that these actual local programs compose.
-/

namespace Congest.Restorable

open NetworkProgram NetworkProgram.Program NodePayload NodeAttempt
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {k bits : ℕ}

abbrev Table := ∀ v, Port (view G v) → List Record

def KnownAt (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits) (vertices : Set Id) : Prop :=
  ∀ v ∈ vertices, ∀ p, (state v).known p = some (payload p)

def Correct (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits) : Prop :=
  ∀ v p value, (state v).known p = some value → value = payload p

def Stores (state : Global G (NodeAttempt.State Id k bits)) (stack : List (Table G)) : Prop :=
  ∀ v, (state v).tables = stack.map (fun table => table v)

def TableRestores (cap duration : ℕ) (payload : Fin k → Value bits)
    (table : Table G) (before after : Set Id) : Prop :=
  ∀ initial : Global G (NodePayload.NodeState Id k bits),
    (∀ v, (initial v).records = table v) →
    (∀ v, (initial v).cap = cap) →
    (∀ v, (initial v).clock = 0) →
    NodePayload.Correct G initial payload →
    (∀ v ∈ after, ∀ p, (initial v).known p = some (payload p)) →
    ∀ choices : (NodePayload.run (Id := Id) k bits duration).Choices,
    ∀ v ∈ before, ∀ p,
      ((NodePayload.run k bits duration).eval G initial choices v).known p = some (payload p)

inductive Chain (cap duration : ℕ) (payload : Fin k → Value bits) :
    List (Table G) → Set Id → Set Id → Prop
  | nil (vertices : Set Id) : Chain cap duration payload [] vertices vertices
  | cons {stack : List (Table G)} {bottom middle top : Set Id} {table : Table G}
      (head : TableRestores G cap duration payload table middle top)
      (tail : Chain cap duration payload stack bottom middle) :
      Chain cap duration payload (table::stack) bottom top

def deliver (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits)) :
    Global G (NodeAttempt.State Id k bits) :=
  fun v => deliveryOutput (view G v) (state v)
    (NodePayload.execution G (fun u => deliveryInput cap (view G u) (state u)) duration v)

theorem deliveryPhase_eval (cap duration : ℕ)
    (state : Global G (NodeAttempt.State Id k bits))
    (choices : (deliveryPhase (Id := Id) k bits cap duration).Choices) :
    (deliveryPhase k bits cap duration).eval G state choices = deliver G cap duration state := by
  simp only [deliveryPhase,eval_focus,NodePayload.run_refines]
  rfl

theorem deliver_correct (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits) (hc : Correct G state payload) :
    Correct G (deliver G cap duration state) payload := by
  exact NodePayload.execution_correct G
    (fun v => deliveryInput cap (view G v) (state v)) payload hc duration

theorem deliver_stores (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (table : Table G) (stack : List (Table G)) (hs : Stores G state (table::stack)) :
    Stores G (deliver G cap duration state) stack := by
  intro v
  change (state v).tables.tail = _
  rw [hs v]
  rfl

theorem deliver_known (cap duration : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (payload : Fin k → Value bits) (table : Table G) (stack : List (Table G))
    (before after : Set Id) (hs : Stores G state (table::stack))
    (hc : Correct G state payload) (hk : KnownAt G state payload after)
    (hr : TableRestores G cap duration payload table before after) :
    KnownAt G (deliver G cap duration state) payload before := by
  let initial := fun v => deliveryInput cap (view G v) (state v)
  have hrecords : ∀ v, (initial v).records = table v := by
    intro v
    change (state v).tables.headD (fun _ => []) = table v
    rw [hs v]
    rfl
  have hchoices : Nonempty (NodePayload.run (Id := Id) k bits duration).Choices := by
    apply Benchmark.deterministic_choices
    change Benchmark.Deterministic ((NodePayload.program k bits).iterate duration)
    clear hr
    induction duration with
    | zero => trivial
    | succ t ih => exact ⟨ih,trivial⟩
  obtain ⟨choices⟩ := hchoices
  have h := hr initial hrecords (fun _ => rfl) (fun _ => rfl) hc hk choices
  rw [NodePayload.run_refines] at h
  exact h

theorem iterate_eval (cap duration T : ℕ) (state : Global G (NodeAttempt.State Id k bits))
    (choices : ((deliveryPhase (Id := Id) k bits cap duration).iterate T).Choices) :
    ((deliveryPhase k bits cap duration).iterate T).eval G state choices =
      (deliver G cap duration)^[T] state := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [eval_iterate_succ,deliveryPhase_eval,ih,Function.iterate_succ_apply']

theorem chain_restores (cap duration : ℕ) (payload : Fin k → Value bits)
    {stack : List (Table G)} {bottom top : Set Id}
    (chain : Chain G cap duration payload stack bottom top)
    (state : Global G (NodeAttempt.State Id k bits))
    (hs : Stores G state stack) (hc : Correct G state payload) (hk : KnownAt G state payload top) :
    KnownAt G ((deliver G cap duration)^[stack.length] state) payload bottom := by
  induction chain generalizing state with
  | nil vertices => exact hk
  | @cons stack bottom middle top table head tail ih =>
      rw [List.length_cons,Function.iterate_succ_apply]
      exact ih _ (deliver_stores G cap duration state table stack hs)
        (deliver_correct G cap duration state payload hc)
        (deliver_known G cap duration state payload table stack middle top hs hc hk head)

theorem actual_stack_restores (cap duration : ℕ) (payload : Fin k → Value bits)
    {stack : List (Table G)} {bottom top : Set Id}
    (chain : Chain G cap duration payload stack bottom top)
    (state : Global G (NodeAttempt.State Id k bits))
    (hs : Stores G state stack) (hc : Correct G state payload) (hk : KnownAt G state payload top)
    (choices : ((deliveryPhase (Id := Id) k bits cap duration).iterate stack.length).Choices) :
    KnownAt G (((deliveryPhase k bits cap duration).iterate stack.length).eval G state choices)
      payload bottom := by
  rw [iterate_eval]
  exact chain_restores G cap duration payload chain state hs hc hk

def active (state : Global G (NodeAttempt.State Id k bits)) : Set Id :=
  {v | (state v).member = true}

def ConstructionCertificate (cap duration : ℕ) (payload : Fin k → Value bits)
    (count : ℕ) (state : Global G (NodeAttempt.State Id k bits)) : Prop :=
  ∃ stack : List (Table G), stack.length = count ∧ Stores G state stack ∧
    Chain G cap duration payload stack Set.univ (active G state)

theorem reset_certificate (cap duration : ℕ) (payload : Fin k → Value bits)
    (state : Global G (NodeAttempt.State Id k bits))
    (choices : (NodeAttempt.reset (Id := Id) (k := k) (payloadBits := bits)).Choices) :
    ConstructionCertificate G cap duration payload 0 (NodeAttempt.reset.eval G state choices) := by
  refine ⟨[],rfl,(fun _ => rfl),?_⟩
  have ha : active G (NodeAttempt.reset.eval G state choices) = Set.univ := by
    ext v
    simp [active,NodeAttempt.reset,eval_local]
  rw [ha]
  exact Chain.nil _

theorem prepend_certificate (cap duration : ℕ) (payload : Fin k → Value bits)
    (count : ℕ) (before after : Global G (NodeAttempt.State Id k bits))
    (hc : ConstructionCertificate G cap duration payload count before)
    (table : Table G) (hpush : ∀ v, (after v).tables = table v :: (before v).tables)
    (hrestore : TableRestores G cap duration payload table (active G before) (active G after)) :
    ConstructionCertificate G cap duration payload (count+1) after := by
  obtain ⟨stack,hlen,hstores,hchain⟩ := hc
  refine ⟨table::stack,by simp [hlen],?_,Chain.cons hrestore hchain⟩
  intro v
  rw [hpush v,hstores v]
  rfl

theorem construction_iterate (cap duration : ℕ) (payload : Fin k → Value bits)
    (body : Program Id (NodeAttempt.State Id k bits) (NodeAttempt.State Id k bits))
    (valid : Global G (NodeAttempt.State Id k bits) → Prop)
    (hpreserve : body.Correct G valid valid)
    (hrestore : ∀ state, valid state → ∀ choices, 0 < (body.law G state).weight choices →
      ∃ table : Table G,
        (∀ v, (body.eval G state choices v).tables = table v :: (state v).tables) ∧
        TableRestores G cap duration payload table (active G state) (active G (body.eval G state choices)))
    (state : Global G (NodeAttempt.State Id k bits)) (hvalid : valid state)
    (hcert : ConstructionCertificate G cap duration payload 0 state)
    (T : ℕ) (choices : (body.iterate T).Choices)
    (hp : 0 < ((body.iterate T).law G state).weight choices) :
    valid ((body.iterate T).eval G state choices) ∧
      ConstructionCertificate G cap duration payload T ((body.iterate T).eval G state choices) := by
  induction T with
  | zero => exact ⟨hvalid,hcert⟩
  | succ T ih =>
      obtain ⟨hp0,hp1⟩ := positive_seq G (body.iterate T) body state choices hp
      obtain ⟨hv,hc⟩ := ih choices.1 hp0
      obtain ⟨table,hpush,hr⟩ := hrestore _ hv choices.2 hp1
      exact ⟨hpreserve _ hv choices.2 hp1,
        prepend_certificate G cap duration payload T _ _ hc table hpush hr⟩

theorem certified_delivery (cap duration count : ℕ) (payload : Fin k → Value bits)
    (state : Global G (NodeAttempt.State Id k bits))
    (hcert : ConstructionCertificate G cap duration payload count state)
    (hc : Correct G state payload) (hk : KnownAt G state payload (active G state))
    (choices : ((deliveryPhase (Id := Id) k bits cap duration).iterate count).Choices) :
    KnownAt G (((deliveryPhase k bits cap duration).iterate count).eval G state choices)
      payload Set.univ := by
  obtain ⟨stack,hlen,hs,hchain⟩ := hcert
  subst count
  exact actual_stack_restores G cap duration payload hchain state hs hc hk choices

section Installed

noncomputable section
variable [LocalSlots.Labeling Id]
variable {Remaining : Type u} [Fintype Remaining] [DecidableEq Remaining]
variable (cfg : PhaseKernel.Config Id Remaining) [DecidableRel cfg.graph.Adj]
variable (color : Remaining → Bool)
local instance blueMembership (c : Remaining → Bool) : DecidablePred (fun v : Id => v ∈ cfg.blue c) :=
  fun _ => Classical.propDecidable _

theorem table_of_installed (trace : cfg.Trace color)
    (hp : 0 < cfg.law.weight ⟨color,trace⟩) (payload : Fin k → Value bits)
    (reference : Global cfg.graph (NodePayload.NodeState Id k bits))
    (hinstalled : NodePayloadDelivery.InstalledRecords cfg color trace hp k bits reference)
    (table : Table cfg.graph) (href : ∀ v, (reference v).records = table v)
    (guess : ℕ) (hk : k ≤ cfg.r*guess) :
    TableRestores cfg.graph cfg.cap (cfg.cap*(8*cfg.H+16*guess)) payload table
      (↑cfg.baseVertices) (↑(cfg.remainingVertices color trace)) := by
  intro initial hrecords hcap hzero hcorrect hknown choices
  apply NodePayloadDelivery.phase_delivers cfg color trace hp k bits initial payload hcorrect
    hzero hcap
  · intro v port record
    rw [hrecords v,← href v]
    exact hinstalled v port record
  · exact hk
  · intro v hv p _
    change (initial v).known p ≠ none
    rw [hknown v hv p]
    simp

end

end Installed

end Congest.Restorable
