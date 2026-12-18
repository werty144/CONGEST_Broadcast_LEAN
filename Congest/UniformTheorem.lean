import Congest.Bootstrap
import Congest.Main

/-!
# Theorem 1.1 from the original local knowledge model

A single program and a single link-width coefficient are selected before
all finite vertex types, graphs, source vertices and input packets. Startup
uses only the node's identifier, numbered incident ports and source-only
packet list. The singleton branch returns immediately. For larger connected
graphs, the actual synchronized standard-BFS trace is concatenated with the
proved continuation. The stated completion time is the length of a literal
prefix of this full trace, at whose actual boundary every packet is known.

This composition theorem is parameterized by a uniform BFS machine and
`MainAnalysis.PriorFacts`. The public `ClosedTheorem.theorem_1_1` constructs
both from proved results and has no related-work hypotheses.
-/

namespace Congest.UniformTheorem

open NetworkProgram NetworkProgram.Program Bootstrap NodePayload

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
universe u

/-- The physical completion witness uses the same nested random choices as
the actual continuation. Its startup segment is an actual raw-port trace. -/
def FullControllerCompleted {Id : Type u} [Fintype Id] [DecidableEq Id]
    (G : SimpleGraph Id) [DecidableRel G.Adj] {Core : View Id → Type u}
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total : ℕ) (state : Global G (ControlLoop.Memory Core))
    (ReadyAt : ∀ node, Core (view G node) → Prop)
    (choices : (ControlLoop.loop bodies success charge total).Choices)
    (startup : List (WireRound G)) (result : Global G (ControlLoop.Memory Core))
    (actualTrace : List (WireRound G)) (time : ℕ) : Prop :=
  ∃ (stop : ℕ) (hstop : stop ≤ total) (suffix : List (WireRound G)),
    (∀ node, ReadyAt node (CompletionTimeline.boundary bodies success charge G state
      total choices stop hstop node).core) ∧
    result = CompletionTimeline.boundary bodies success charge G state total choices stop hstop ∧
    actualTrace = (startup ++
      ((ControlLoop.loop bodies success charge stop).transcript G state
        (CompletionTimeline.prefixChoices bodies success charge total choices stop hstop)).map (eraseRound G)) ++ suffix ∧
    time = (startup ++
      ((ControlLoop.loop bodies success charge stop).transcript G state
        (CompletionTimeline.prefixChoices bodies success charge total choices stop hstop)).map (eraseRound G)).length

theorem append_completed {Id : Type u} [Fintype Id] [DecidableEq Id]
    (G : SimpleGraph Id) [DecidableRel G.Adj] {Core : View Id → Type u}
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total : ℕ) (state : Global G (ControlLoop.Memory Core))
    (ReadyAt : ∀ node, Core (view G node) → Prop)
    (choices : (ControlLoop.loop bodies success charge total).Choices)
    (startup : List (WireRound G)) (result : Global G (ControlLoop.Memory Core))
    (actualTrace : List (WireRound G)) (time : ℕ)
    (hcompleted : Main.ControllerCompleted G bodies success charge total state ReadyAt choices startup.length time)
    (hresult : result = (ControlLoop.loop bodies success charge total).eval G state choices)
    (htrace : actualTrace = startup ++
      ((ControlLoop.loop bodies success charge total).transcript G state choices).map (eraseRound G)) :
    FullControllerCompleted G bodies success charge total state ReadyAt choices startup result actualTrace time := by
  obtain ⟨stop,hstop,suffix,hready,hstate,hprefix,htime⟩ := hcompleted
  refine ⟨stop,hstop,suffix.map (eraseRound G),hready,hresult.trans hstate,?_,?_⟩
  · rw [htrace,hprefix,List.map_append,List.append_assoc]
  · simpa only [List.length_append,List.length_map] using htime

/-- Clock equality is transported while the controller remains abstract. -/
theorem append_completed_with_time {Id : Type u} [Fintype Id] [DecidableEq Id]
    (G : SimpleGraph Id) [DecidableRel G.Adj] {Core : View Id → Type u}
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total : ℕ) (state : Global G (ControlLoop.Memory Core))
    (ReadyAt : ∀ node, Core (view G node) → Prop)
    (choices : (ControlLoop.loop bodies success charge total).Choices)
    (startup : List (WireRound G)) (result : Global G (ControlLoop.Memory Core))
    (actualTrace : List (WireRound G)) (time setup observed : ℕ)
    (hstartup : startup.length = setup) (htime : time = observed)
    (hcompleted : Main.ControllerCompleted G bodies success charge total state ReadyAt choices setup observed)
    (hresult : result = (ControlLoop.loop bodies success charge total).eval G state choices)
    (htrace : actualTrace = startup ++
      ((ControlLoop.loop bodies success charge total).transcript G state choices).map (eraseRound G)) :
    FullControllerCompleted G bodies success charge total state ReadyAt choices startup result actualTrace time := by
  apply append_completed G bodies success charge total state ReadyAt choices startup result actualTrace time ?_ hresult htrace
  rw [hstartup,htime]
  exact hcompleted

private theorem positive_of_equal {left right : ℝ} (heq : left = right) (hp : 0 < left) : 0 < right := heq ▸ hp

/-- Keep the source program opaque while transporting its observed clock. -/
theorem observed_transport {Id : Type u} [Fintype Id] [DecidableEq Id]
    (G : SimpleGraph Id) [DecidableRel G.Adj] {Core : View Id → Type u}
    (left right : Program Id (ControlLoop.Memory Core) (ControlLoop.Memory Core))
    (leftState rightState : Global G (ControlLoop.Memory Core)) (source : Id)
    (leftChoices : left.Choices) (rightChoices : right.Choices)
    (heval : left.eval G leftState leftChoices = right.eval G rightState rightChoices) :
    Main.Observed G left leftState source leftChoices = Main.Observed G right rightState source rightChoices :=
  congrArg (fun state => (state source).elapsed) heval

/-- Exact observable expectations transfer the full stopping-time tail. -/
theorem observed_tail_transport {Id : Type u} [Fintype Id] [DecidableEq Id]
    (G : SimpleGraph Id) [DecidableRel G.Adj] {Core : View Id → Type u}
    (left right : Program Id (ControlLoop.Memory Core) (ControlLoop.Memory Core))
    (leftState rightState : Global G (ControlLoop.Memory Core)) (source : Id)
    (bound δ : ℝ)
    (hexpect : left.expect G leftState (fun state => if bound < ((state source).elapsed:ℝ) then 1 else 0) =
      right.expect G rightState (fun state => if bound < ((state source).elapsed:ℝ) then 1 else 0))
    (htail : (right.law G rightState).expect (fun choices => if
      bound < (Main.Observed G right rightState source choices:ℝ) then 1 else 0) ≤ δ) :
    (left.law G leftState).expect (fun choices => if
      bound < (Main.Observed G left leftState source choices:ℝ) then 1 else 0) ≤ δ := by
  change left.expect G leftState (fun state => if bound < ((state source).elapsed:ℝ) then 1 else 0) ≤ δ
  rw [hexpect]
  exact htail

/-- Refine a complete abstract controller without unfolding any concrete
source program during existential elimination. -/
theorem completion_from_refinement {Id : Type u} [Fintype Id] [DecidableEq Id]
    (G : SimpleGraph Id) [DecidableRel G.Adj] {Core : View Id → Type u}
    (bodies : ℕ → Program Id Core Core) (success : ∀ view, Core view → Bool)
    (charge : ℕ → ℕ) (total : ℕ) (state : Global G (ControlLoop.Memory Core))
    (ReadyAt : ∀ node, Core (view G node) → Prop) (source : Id)
    (left : Program Id (ControlLoop.Memory Core) (ControlLoop.Memory Core))
    (leftState : Global G (ControlLoop.Memory Core)) (leftChoices : left.Choices)
    (startup : List (WireRound G)) (actualTrace : List (WireRound G)) (setup : ℕ)
    (hstartup : startup.length = setup)
    (hp : 0 < (left.law G leftState).weight leftChoices)
    (hrefines : ∃ choices : (ControlLoop.loop bodies success charge total).Choices,
      left.eval G leftState leftChoices = (ControlLoop.loop bodies success charge total).eval G state choices ∧
      (left.law G leftState).weight leftChoices = ((ControlLoop.loop bodies success charge total).law G state).weight choices ∧
      actualTrace = startup ++ ((ControlLoop.loop bodies success charge total).transcript G state choices).map (eraseRound G))
    (hcomplete : ∀ choices, 0 < ((ControlLoop.loop bodies success charge total).law G state).weight choices →
      Main.ControllerCompleted G bodies success charge total state ReadyAt choices setup
        (Main.Observed G (ControlLoop.loop bodies success charge total) state source choices)) :
    ∃ choices : (ControlLoop.loop bodies success charge total).Choices,
      FullControllerCompleted G bodies success charge total state ReadyAt choices startup
        (left.eval G leftState leftChoices) actualTrace (Main.Observed G left leftState source leftChoices) := by
  obtain ⟨choices,heval,hweight,htrace⟩ := hrefines
  refine ⟨choices,?_⟩
  exact append_completed_with_time G bodies success charge total state ReadyAt choices
    startup (left.eval G leftState leftChoices) actualTrace
    (Main.Observed G left leftState source leftChoices) setup
    (Main.Observed G (ControlLoop.loop bodies success charge total) state source choices)
    hstartup (observed_transport G left (ControlLoop.loop bodies success charge total)
      leftState state source leftChoices choices heval)
    (hcomplete choices (positive_of_equal hweight hp)) heval htrace

/-- Both startup and the new protocol use this fixed coefficient. -/
def linkCoefficient {idExponent packetExponent : ℕ}
    (reference : UniformBFSReference.{u} idExponent packetExponent) (payloadExponent : ℕ) : ℕ :=
  max (reference.bitConstant*(1+idExponent+packetExponent))
    (118+idExponent+packetExponent+payloadExponent)

section Instance

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
variable {idExponent packetExponent : ℕ}
variable (program : UniformProgram.{u} idExponent packetExponent)
variable (source : V) (k bits : ℕ) (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
variable (ids : V ↪ ℕ) (hid : ∀ v, ids v ≤ (Fintype.card V)^idExponent)
variable (payload : Fin k → Packet bits)

local notation "data" => GraphData.data G hG source k hk hn
local notation "shared" => canonicalShared G source k
local notation "valid" => canonical_valid G source k hG hk hn
local notation "startupTime" => program.reference.roundConstant*GraphData.radius G source
local notation "selected" => program.select (bits := bits) ids shared valid hid
local notation "post" => NodeProtocol.program data program.accuracy program.reference.roundConstant bits idExponent ids hid
local notation "initial" => NodeProtocolCorrect.initial G data program.reference.roundConstant bits source payload
local notation "startupTrace" => Bootstrap.transcript G (program.start V bits ids) source payload startupTime
local notation "bindLaw" => program.bindLaw G ids source payload startupTime shared valid hid
local notation "bindEval" => program.bindEval G ids source payload startupTime shared valid hid
local notation "bindTrace" => program.bindTranscript G ids source payload startupTime shared valid hid

/-- Elapsed time is observed in the actual final local memory. The theorem
below identifies it with a literal full-transcript prefix length. -/
def elapsed (choices : (selected).code.Choices) : ℕ :=
  Main.Observed G (selected).code
    (program.bindState G ids source payload startupTime shared valid hid) source choices

def CompletedAt (choices : (selected).code.Choices) (time : ℕ) : Prop :=
  ∃ postChoices : (post).Choices,
    FullControllerCompleted G (NodeProtocol.body data program.accuracy bits idExponent ids hid)
      NodeAttempt.success (NodeProtocol.charge data program.accuracy program.reference.roundConstant)
      (NodeProtocol.last data+1) initial
      (fun _ memory => ∀ packet, memory.known packet = some (payload packet))
      postChoices startupTrace (bindEval choices) (bindTrace choices) time

/-- Full, raw-port-to-delivery conclusions; every word refers to the actual
combined wire trace, and every probability uses its actual choice law. -/
structure Guarantees (payloadExponent lowerFactor coefficient : ℕ)
    (α comparison : ℝ) (optimal : ℕ) : Prop where
  packet_width_positive : 0 < bits
  starts_BFS : ∀ v,
    program.startOrReturn ids (rawView G v) (inputAt source payload v) =
      Sum.inr (initialState G (program.start V bits ids) source payload v)
  synchronized : program.BindReady G ids source payload startupTime shared
  message_size : ∀ choices (entry : WireRound G), entry ∈ bindTrace choices →
    ∀ edge word, entry edge = some word → word < 2^(coefficient*Nat.clog 2 (Fintype.card V))
  always_completes : ∀ choices, 0 < (bindLaw).weight choices →
    CompletedAt G hG program source k bits hk hn ids hid payload choices
      (elapsed G hG program source k bits hk hn ids hid payload choices)
  worst_case : ∀ choices,
    (elapsed G hG program source k bits hk hn ids hid payload choices:ℝ) ≤
      Asymptotics.roundConstant program.accuracy program.reference.roundConstant *
        ((G.diam:ℝ)+k)*(Real.log (Fintype.card V:ℝ))^3
  optimal_with_high_probability :
    (bindLaw).expect (fun choices => if
      (Asymptotics.roundConstant program.accuracy program.reference.roundConstant*comparison)*
        (optimal:ℝ)*(Real.log (Fintype.card V:ℝ))^3 <
        (elapsed G hG program source k bits hk hn ids hid payload choices:ℝ) then 1 else 0) ≤
          (Fintype.card V:ℝ)^(-α)

private theorem observed_eq (choices : (selected).code.Choices) (postChoices : (post).Choices)
    (heval : bindEval choices = (post).eval G initial postChoices) :
    elapsed G hG program source k bits hk hn ids hid payload choices =
      Main.elapsed G hG source k bits hk hn program.accuracy program.reference.roundConstant
        idExponent ids hid payload postChoices :=
  observed_transport G (selected).code post
    (program.bindState G ids source payload startupTime shared valid hid) initial
    source choices postChoices heval

theorem completion (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (choices : (selected).code.Choices) (hp : 0 < (bindLaw).weight choices) :
    CompletedAt G hG program source k bits hk hn ids hid payload choices
      (elapsed G hG program source k bits hk hn ids hid payload choices) :=
  completion_from_refinement G (NodeProtocol.body data program.accuracy bits idExponent ids hid)
    NodeAttempt.success (NodeProtocol.charge data program.accuracy program.reference.roundConstant)
    (NodeProtocol.last data+1) initial
    (fun _ memory => ∀ packet, memory.known packet = some (payload packet)) source
    (selected).code (program.bindState G ids source payload startupTime shared valid hid)
    choices startupTrace (bindTrace choices) startupTime
    (Bootstrap.transcript_length G (program.start V bits ids) source payload startupTime) hp
    (bind_refines G program ids source payload hG hk hn hid hpackets choices)
    (Main.completes G hG source k bits hk hn program.accuracy program.reference.roundConstant
      idExponent ids hid payload)

theorem worst_case (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (choices : (selected).code.Choices) :
    (elapsed G hG program source k bits hk hn ids hid payload choices:ℝ) ≤
      Asymptotics.roundConstant program.accuracy program.reference.roundConstant *
        ((G.diam:ℝ)+k)*(Real.log (Fintype.card V:ℝ))^3 := by
  obtain ⟨postChoices,heval,_hweight,_htrace⟩ :=
    bind_refines G program ids source payload hG hk hn hid hpackets choices
  rw [observed_eq G hG program source k bits hk hn ids hid payload choices postChoices heval]
  exact Main.worst_case G hG source k bits hk hn program.accuracy
    program.reference.roundConstant idExponent ids hid payload postChoices

theorem tail (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (bound δ : ℝ)
    (htail : ((post).law G initial).expect (fun choices => if
      bound < (Main.elapsed G hG source k bits hk hn program.accuracy program.reference.roundConstant
        idExponent ids hid payload choices:ℝ) then 1 else 0) ≤ δ) :
    (bindLaw).expect (fun choices => if
      bound < (elapsed G hG program source k bits hk hn ids hid payload choices:ℝ) then 1 else 0) ≤ δ :=
  observed_tail_transport G (selected).code post
    (program.bindState G ids source payload startupTime shared valid hid) initial source bound δ
    (bind_expect G program ids source payload hG hk hn hid hpackets
      (fun state => if bound < ((state source).elapsed:ℝ) then 1 else 0)) htail

theorem message_size (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (coefficient : ℕ)
    (hbfs : program.reference.bitConstant*(1+idExponent+packetExponent) ≤ coefficient)
    (hpost : (post).maxBits ≤ coefficient*Nat.clog 2 (Fintype.card V))
    (choices : (selected).code.Choices) (entry : WireRound G) (hentry : entry ∈ bindTrace choices)
    (edge : DirectedEdge G) (word : ℕ) (hword : entry edge = some word) :
    word < 2^(coefficient*Nat.clog 2 (Fintype.card V)) :=
  bind_wire_bound G program ids source payload hG hk hn hid hpackets choices
    (coefficient*Nat.clog 2 (Fintype.card V)) (Nat.mul_le_mul_right _ hbfs)
    hpost entry hentry edge word hword

theorem of_post_guarantees (payloadExponent lowerFactor coefficient : ℕ)
    (hpackets : k ≤ (Fintype.card V)^packetExponent)
    (hlower : Nat.clog 2 (Fintype.card V) ≤ lowerFactor*bits)
    (hbfs : program.reference.bitConstant*(1+idExponent+packetExponent) ≤ coefficient)
    (hpost : 118+idExponent+packetExponent+payloadExponent ≤ coefficient)
    (α comparison : ℝ) (optimal : ℕ)
    (proof : Main.Guarantees G hG source k bits hk hn program.accuracy program.reference.roundConstant
      idExponent ids hid payload packetExponent payloadExponent α comparison optimal) :
    Guarantees G hG program source k bits hk hn ids hid payload
      payloadExponent lowerFactor coefficient α comparison optimal := by
  exact ⟨Main.word_bits_positive hn hlower,
    nonsingleton_startOrReturn G program ids source payload hG hn,
    bindReady_at G program ids source payload hG hk hn hid hpackets,
    message_size G hG program source k bits hk hn ids hid payload hpackets coefficient hbfs
      (proof.message_size.trans (Nat.mul_le_mul_right _ hpost)),
    completion G hG program source k bits hk hn ids hid payload hpackets,
    worst_case G hG program source k bits hk hn ids hid payload hpackets,
    tail G hG program source k bits hk hn ids hid payload hpackets _ _ proof.optimal_with_high_probability⟩

end Instance

/-- The singleton instruction completes locally in zero rounds, using no
neighbor identifier information or BFS output. -/
theorem singleton {idExponent packetExponent : ℕ}
    (program : UniformProgram.{u} idExponent packetExponent)
    {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (source : V) (k bits : ℕ) (ids : V ↪ ℕ) (payload : Fin k → Packet bits)
    (hn : Fintype.card V = 1) :
    ∀ v, program.startOrReturn ids (rawView G v) (inputAt source payload v) =
      Sum.inl (some (List.ofFn payload)) :=
  singleton_startOrReturn G program ids source payload hn

/-- A uniform protocol with the claimed worst-case and high-probability
competitive guarantees. The selected code and all coefficients precede
all graphs, finite vertex types, packet counts and source locations. -/
theorem theorem_1_1 (α : ℝ) (idExponent packetExponent payloadExponent lowerFactor : ℕ)
    (comparison : ℝ) (reference : UniformBFSReference.{u} idExponent packetExponent) :
    ∃ program : UniformProgram.{u} idExponent packetExponent,
      program.reference = reference ∧
      (∀ (V : Type u) [Fintype V] [LinearOrder V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (source : V) (k bits : ℕ)
        (ids : V ↪ ℕ) (payload : Fin k → Packet bits), Fintype.card V = 1 →
        ∀ v, program.startOrReturn ids (rawView G v) (inputAt source payload v) =
          Sum.inl (some (List.ofFn payload))) ∧
      (∀ (V : Type u) [Fintype V] [LinearOrder V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
        (source : V) (k bits : ℕ) (hk : 0 < k) (hn : 2 ≤ Fintype.card V)
        (ids : V ↪ ℕ) (hid : ∀ v, ids v ≤ (Fintype.card V)^idExponent)
        (payload : Fin k → Packet bits)
        (hpackets : k ≤ (Fintype.card V)^packetExponent)
        (hlower : Nat.clog 2 (Fintype.card V) ≤ lowerFactor*bits)
        (hupper : bits ≤ payloadExponent*Nat.clog 2 (Fintype.card V))
        (prior : MainAnalysis.PriorFacts G source k bits
          (linkCoefficient reference payloadExponent*Nat.clog 2 (Fintype.card V)) comparison),
        Guarantees G hG program source k bits hk hn ids hid payload
          payloadExponent lowerFactor (linkCoefficient reference payloadExponent) α comparison
          (Benchmark.OPT G source k bits
            (linkCoefficient reference payloadExponent*Nat.clog 2 (Fintype.card V)))) := by
  obtain ⟨a,ha⟩ := Main.theorem_1_1.{u} α reference.roundConstant idExponent packetExponent
    payloadExponent lowerFactor (linkCoefficient reference payloadExponent) comparison (le_max_right _ _)
  let program : UniformProgram.{u} idExponent packetExponent := ⟨reference,a⟩
  refine ⟨program,rfl,?_,?_⟩
  · intro V _ _ G _ source k bits ids payload hn
    exact singleton program G source k bits ids payload hn
  · intro V _ _ G _ hG source k bits hk hn ids hid payload hpackets hlower hupper prior
    have hproof := (ha V G hG source k bits hk hn ids hid payload hpackets hlower hupper prior).2.2
    exact of_post_guarantees G hG program source k bits hk hn ids hid payload
      payloadExponent lowerFactor (linkCoefficient reference payloadExponent) hpackets hlower
      (le_max_left _ _) (le_max_right _ _) α comparison _ hproof

end
end Congest.UniformTheorem
