import Congest.NodeProtocolCorrect
import Congest.NodeProtocolRuntime
import Congest.MainProbability

/-!
# Main theorem: a concrete universally competitive broadcast protocol

The statement concerns the actual message interpreter and its actual finite
randomness law.  The bounded completion time is witnessed by a literal
prefix of that interpreter's physical transcript.  All phase, optimizer,
sampling, installation, delivery and control facts used below are proved.
The separately named prior-work contracts are the only mathematical inputs
that are left to the cited literature.
-/

namespace Congest.Main

open NetworkProgram NetworkProgram.Program NodePayload
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
universe u

private theorem forget_second {N : ℕ} {T : Type*}
    {A B C D : (stop : ℕ) → stop ≤ N → T → Prop}
    (h : ∃ stop hs suffix, A stop hs suffix ∧ B stop hs suffix ∧ C stop hs suffix ∧ D stop hs suffix) :
    ∃ stop hs suffix, A stop hs suffix ∧ C stop hs suffix ∧ D stop hs suffix := by
  obtain ⟨stop,hs,suffix,ha,_hb,hc,hd⟩ := h
  exact ⟨stop,hs,suffix,ha,hc,hd⟩

private theorem enlarge_radius (time A r d k L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hr : r ≤ d) (ht : time ≤ A*(r+k)*L^3) : time ≤ A*(d+k)*L^3 := by
  have hm := mul_le_mul_of_nonneg_left hr (mul_nonneg hA (pow_nonneg hL 3))
  nlinarith


/-- The observed counter as a generic projection, before specializing the
large concrete source program. -/
def Observed {Id : Type u} [Fintype Id] [DecidableEq Id]
    (graph : SimpleGraph Id) [DecidableRel graph.Adj] {Core : View Id → Type u}
    (program : Program Id (ControlLoop.Memory Core) (ControlLoop.Memory Core))
    (state : Global graph (ControlLoop.Memory Core)) (source : Id) (choices : program.Choices) : ℕ :=
  (program.eval graph state choices source).elapsed

/-- A small opaque bridge prevents the kernel from unfolding the concrete
network program while converting an observed-counter bound. -/
theorem observed_le {Id : Type u} [Fintype Id] [DecidableEq Id]
    (graph : SimpleGraph Id) [DecidableRel graph.Adj] {Core : View Id → Type u}
    (program : Program Id (ControlLoop.Memory Core) (ControlLoop.Memory Core))
    (state : Global graph (ControlLoop.Memory Core)) (source : Id) (choices : program.Choices)
    (bound : ℝ) (h : ((program.eval graph state choices source).elapsed:ℝ) ≤ bound) :
    (Observed graph program state source choices:ℝ) ≤ bound := h

/-- A generic completion predicate keeps the concrete source program opaque
when the kernel checks the final projection. -/
def ControllerCompleted {Id : Type u} [Fintype Id] [DecidableEq Id]
    (graph : SimpleGraph Id) [DecidableRel graph.Adj] {Core : View Id → Type u}
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total : ℕ) (state : Global graph (ControlLoop.Memory Core))
    (ReadyAt : ∀ node, Core (view graph node) → Prop)
    (choices : (ControlLoop.loop bodies success charge total).Choices) (startup time : ℕ) : Prop :=
  ∃ (stop : ℕ) (hstop : stop ≤ total) (suffix : List (RoundTranscript graph)),
    (∀ node, ReadyAt node (CompletionTimeline.boundary bodies success charge graph state
      total choices stop hstop node).core) ∧
    (ControlLoop.loop bodies success charge total).eval graph state choices =
      CompletionTimeline.boundary bodies success charge graph state total choices stop hstop ∧
    (ControlLoop.loop bodies success charge total).transcript graph state choices =
      (ControlLoop.loop bodies success charge stop).transcript graph state
        (CompletionTimeline.prefixChoices bodies success charge total choices stop hstop) ++ suffix ∧
    time = startup + ((ControlLoop.loop bodies success charge stop).transcript graph state
      (CompletionTimeline.prefixChoices bodies success charge total choices stop hstop)).length

private theorem controller_completed {Id : Type u} [Fintype Id] [DecidableEq Id]
    (graph : SimpleGraph Id) [DecidableRel graph.Adj] {Core : View Id → Type u}
    (source : Id) (Inv : Global graph Core → Prop)
    (ReadyAt : ∀ node, Core (view graph node) → Prop)
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (last : ℕ)
    (hbodies : ∀ t < last+1, ControlInvariant.BodyContract graph source Inv
      (fun state => ∀ node, ReadyAt node (state node)) (bodies t) success)
    (hlast : ∀ state, Inv state → ∀ choices, 0 < ((bodies last).law graph state).weight choices →
      success (view graph source) ((bodies last).eval graph state choices source) = true)
    (hcharge : ∀ t < last+1, (bodies t).rounds ≤ charge t)
    (state : Global graph (ControlLoop.Memory Core))
    (hvalid : ControlInvariant.Valid graph source Inv (fun state => ∀ node, ReadyAt node (state node)) state)
    (choices : (ControlLoop.loop bodies success charge (last+1)).Choices)
    (hp : 0 < ((ControlLoop.loop bodies success charge (last+1)).law graph state).weight choices)
    (startup : ℕ) (hstartup : (state source).elapsed = startup) :
    ControllerCompleted graph bodies success charge (last+1) state ReadyAt choices startup
      (Observed graph (ControlLoop.loop bodies success charge (last+1)) state source choices) := by
  obtain ⟨stop,hs,suffix,hready,hstate,htranscript,htime⟩ :=
    ControlInvariant.physical_completion graph source Inv ReadyAt bodies success charge last
      hbodies hlast hcharge state hvalid choices hp
  rw [hstartup] at htime
  exact ⟨stop,hs,suffix,hready,hstate,htranscript,htime⟩

private theorem runtime_diameter {Id : Type u} [Fintype Id] [LinearOrder Id]
    (C : Runtime.Context Id) [DecidableRel C.graph.Adj]
    (a bfs bits exponent : ℕ) (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ C.data.n^exponent)
    (state : Global C.graph (ControlLoop.Memory (NodeAttempt.State Id C.data.k bits)))
    (hinitial : (state C.source).elapsed ≤ bfs*C.data.R)
    (choices : (NodeProtocolRuntime.P C a bfs bits exponent ids hid).Choices)
    (diameter : ℕ) (hdiam : C.data.R ≤ diameter) :
    (Observed C.graph (NodeProtocolRuntime.P C a bfs bits exponent ids hid) state C.source choices:ℝ) ≤
      Asymptotics.roundConstant a bfs*((diameter:ℝ)+C.data.k)*(Real.log (C.data.n:ℝ))^3 := by
  have hh := NodeProtocolRuntime.worst_case C a bfs bits exponent ids hid state hinitial choices
  have hR : (C.data.R:ℝ) ≤ diameter := by exact_mod_cast hdiam
  have hlog : 0 ≤ Real.log (C.data.n:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ C.data.n by have := C.data.n_large; omega))
  exact observed_le C.graph (NodeProtocolRuntime.P C a bfs bits exponent ids hid) state C.source choices _
    (enlarge_radius _ _ _ _ _ _ (Asymptotics.roundConstant_nonneg a bfs) hlog hR hh)

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
variable (source : V) (k bits : ℕ) (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
variable (a bfs idExponent : ℕ) (ids : V ↪ ℕ)
variable (hid : ∀ v, ids v ≤ (Fintype.card V)^idExponent)
variable (payload : Fin k → Value bits)

local notation "data" => GraphData.data G hG source k hk hn
local notation "P" => NodeProtocol.program data a bfs bits idExponent ids hid
local notation "initial" => NodeProtocolCorrect.initial G data bfs bits source payload

/-- The observed stopping time, including the synchronized BFS setup. -/
def elapsed (choices : (P).Choices) : ℕ := Observed G P initial source choices

/-- A concrete completion witness.  The successful prefix uses the very
same local random choices as the full run; its edge transcript is literally
a prefix, every node holds the original values, and its physical length
equals the stated time after adding the proved BFS setup budget. -/
def CompletedAt (choices : (P).Choices) (time : ℕ) : Prop :=
  ControllerCompleted G (NodeProtocol.body data a bits idExponent ids hid) NodeAttempt.success
    (NodeProtocol.charge data a bfs) (NodeProtocol.last data+1) initial
    (fun _ memory => ∀ packet, memory.known packet = some (payload packet)) choices (bfs*(data).R) time

theorem completes (choices : (P).Choices)
    (hp : 0 < ((P).law G initial).weight choices) :
    CompletedAt G hG source k bits hk hn a bfs idExponent ids hid payload choices
      (elapsed G hG source k bits hk hn a bfs idExponent ids hid payload choices) := by
  exact controller_completed G source (NodeProtocolCorrect.Invariant G source payload)
    (NodeProtocolCorrect.ReadyAt G payload) (NodeProtocol.body data a bits idExponent ids hid)
    NodeAttempt.success (NodeProtocol.charge data a bfs) (NodeProtocol.last data)
    (fun j _ => NodeProtocolCorrect.body_contract G source payload hG hk hn a idExponent ids hid j)
    (fun state _ choices _ => NodeProtocolCorrect.last_success G source hG hk hn a idExponent ids hid state choices)
    (fun j _ => NodeProtocol.body_round_bound data a bfs bits idExponent ids hid j)
    initial (NodeProtocolCorrect.initial_valid G data bfs bits source payload) choices hp (bfs*(data).R) rfl

theorem worst_case (choices : (P).Choices) :
    (elapsed G hG source k bits hk hn a bfs idExponent ids hid payload choices:ℝ) ≤
      Asymptotics.roundConstant a bfs*((G.diam:ℝ)+k)*(Real.log (Fintype.card V:ℝ))^3 := by
  let C := GraphData.context G hG source k hk hn
  letI : DecidableRel C.graph.Adj := inferInstanceAs (DecidableRel G.Adj)
  exact runtime_diameter C a bfs bits idExponent ids hid
    initial le_rfl choices G.diam (GraphData.radius_le_diameter G hG source)

/-- All quantitative and operational conclusions of Theorem 1.1, with
explicit constants and a fixed link alphabet for the minimax benchmark. -/
structure Guarantees (packetExponent payloadExponent : ℕ) (α comparison : ℝ) (optimal : ℕ) : Prop where
  message_size : (P).maxBits ≤
    (118+idExponent+packetExponent+payloadExponent)*Nat.clog 2 (Fintype.card V)
  always_completes : ∀ choices, 0 < ((P).law G initial).weight choices →
    CompletedAt G hG source k bits hk hn a bfs idExponent ids hid payload choices
      (elapsed G hG source k bits hk hn a bfs idExponent ids hid payload choices)
  worst_case : ∀ choices,
    (elapsed G hG source k bits hk hn a bfs idExponent ids hid payload choices:ℝ) ≤
      Asymptotics.roundConstant a bfs*((G.diam:ℝ)+k)*(Real.log (Fintype.card V:ℝ))^3
  optimal_with_high_probability :
    ((P).law G initial).expect (fun choices => if
      (Asymptotics.roundConstant a bfs*comparison)*(optimal:ℝ)*(Real.log (Fintype.card V:ℝ))^3 <
        (elapsed G hG source k bits hk hn a bfs idExponent ids hid payload choices:ℝ) then 1 else 0) ≤
          (Fintype.card V:ℝ)^(-α)

theorem observed_tail {Id : Type u} [Fintype Id] [DecidableEq Id]
    (graph : SimpleGraph Id) [DecidableRel graph.Adj] {Core : View Id → Type u}
    (program : Program Id (ControlLoop.Memory Core) (ControlLoop.Memory Core))
    (state : Global graph (ControlLoop.Memory Core)) (origin : Id) (bound δ : ℝ)
    (h : program.expect graph state
      (fun result => if bound < ((result origin).elapsed:ℝ) then 1 else 0) ≤ δ) :
    (program.law graph state).expect (fun choices =>
      if bound < (Observed graph program state origin choices:ℝ) then 1 else 0) ≤ δ := h

/-- The combined result for the explicit post-startup source program. The
only unproved mathematical inputs are the named prior-work contracts. -/
theorem proved_protocol (packetExponent payloadExponent linkBits : ℕ)
    (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (hpayload : bits ≤ payloadExponent*Nat.clog 2 (Fintype.card V))
    (α comparison : ℝ)
    (prior : MainAnalysis.PriorFacts G source k bits linkBits comparison)
    (hα : α ≤ (a:ℝ)+1) :
    Guarantees G hG source k bits hk hn a bfs idExponent ids hid payload
      packetExponent payloadExponent α comparison (Benchmark.OPT G source k bits linkBits) := by
  refine ⟨NodeProtocol.program_bit_bound data a bfs bits idExponent packetExponent payloadExponent
    ids hid hpackets hpayload,
    completes G hG source k bits hk hn a bfs idExponent ids hid payload,
    worst_case G hG source k bits hk hn a bfs idExponent ids hid payload,?_⟩
  exact observed_tail G P initial source _ _
    (MainProbability.high_probability G hG source k bits hk hn a bfs idExponent ids hid payload
      linkBits comparison prior α hα)

theorem word_bits_positive {n width lowerFactor : ℕ} (hn : 2 ≤ n)
    (hlower : Nat.clog 2 n ≤ lowerFactor*width) : 0 < width := by
  have hlog := Nat.clog_pos (by decide : 1 < 2) hn
  by_contra h
  have hz : width = 0 := by omega
  simp only [hz,Nat.mul_zero] at hlower
  omega

/-- Uniform choice of accuracy and constants for the non-singleton branch
of Theorem 1.1. The link-width coefficient and the lower/upper packet-width
constants are fixed before the graph. Startup from the original knowledge
model and the singleton branch are composed in `UniformTheorem`. -/
theorem theorem_1_1 (α : ℝ)
    (bfs idExponent packetExponent payloadExponent lowerFactor linkCoefficient : ℕ)
    (comparison : ℝ) (hlink : 118+idExponent+packetExponent+payloadExponent ≤ linkCoefficient) :
    ∃ a : ℕ, ∀ (V : Type u) [Fintype V] [LinearOrder V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
      (source : V) (k bits : ℕ) (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
      (ids : V ↪ ℕ) (hid : ∀ v, ids v ≤ (Fintype.card V)^idExponent)
      (payload : Fin k → Value bits)
      (hpackets : k ≤ (Fintype.card V)^packetExponent)
      (hlower : Nat.clog 2 (Fintype.card V) ≤ lowerFactor*bits)
      (hupper : bits ≤ payloadExponent*Nat.clog 2 (Fintype.card V))
      (prior : MainAnalysis.PriorFacts G source k bits
        (linkCoefficient*Nat.clog 2 (Fintype.card V)) comparison),
      0 < bits ∧
      (NodeProtocol.program (GraphData.data G hG source k hk hn) a bfs bits idExponent ids hid).maxBits ≤
        linkCoefficient*Nat.clog 2 (Fintype.card V) ∧
      Guarantees G hG source k bits hk hn a bfs idExponent ids hid payload
        packetExponent payloadExponent α comparison
        (Benchmark.OPT G source k bits (linkCoefficient*Nat.clog 2 (Fintype.card V))) := by
  obtain ⟨a,ha⟩ := Asymptotics.failure_parameter_exists α
  refine ⟨a,?_⟩
  intro V _ _ G _ hG source k bits hk hn ids hid payload hpackets hlower hupper prior
  have hproof := proved_protocol G hG source k bits hk hn a bfs idExponent ids hid payload
    packetExponent payloadExponent (linkCoefficient*Nat.clog 2 (Fintype.card V))
    hpackets hupper α comparison prior ha
  exact ⟨word_bits_positive hn hlower,
    hproof.message_size.trans (Nat.mul_le_mul_right _ hlink),hproof⟩

end
end Congest.Main
