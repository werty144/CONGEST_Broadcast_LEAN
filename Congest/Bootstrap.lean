import Congest.NodeProtocol
import Congest.GraphData

/-!
# Uniform startup from identifiers, incident ports and source input

The only unproved component is an explicitly supplied standard BFS
reference, as cited in the paper's Appendix A.1 ([32], Peleg). Its code is
one port machine chosen before the graph or a finite vertex enumeration.
The reference contract concerns only BFS/metadata discovery, including the
initial exchange of neighbor identifiers. All padding, local continuation
selection and singleton behavior below are proved.
-/

namespace Congest.Bootstrap

open NetworkProgram NetworkProgram.Program

universe u

/-- Before startup, a node knows its own identifier and numbered incident
ports. Neighbor identifiers are deliberately absent. -/
structure RawView (Id : Type u) where
  self : Id
  ports : ℕ

abbrev Packet (bits : ℕ) := Fin (2^bits)
abbrev RawInput (bits : ℕ) := Option (List (Packet bits))

structure Shared where
  n : ℕ
  R : ℕ
  k : ℕ
  degree : ℕ
  deriving DecidableEq

structure Learned (Id : Type u) (bits : ℕ) where
  shared : Shared
  depth : ℕ
  neighbors : Finset Id
  input : RawInput bits

/-- A single deterministic local machine. Neither its state type nor any
data-producing field receives a graph, n, a source ID, or a vertex list. -/
structure PortMachine (Id : Type u) (bits : ℕ) where
  State : RawView Id → Type u
  initial : ∀ view, RawInput bits → State view
  send : ∀ view, State view → Fin view.ports → Option ℕ
  update : ∀ view, State view → (Fin view.ports → Option ℕ) → State view
  done : ∀ view, State view → Bool
  output : ∀ view, State view → Learned Id bits

/-- A local clock pads an already finished BFS node until C times its own
learned radius. The code contains no externally supplied stopping time. -/
def clocked {Id : Type u} {bits : ℕ} (machine : PortMachine Id bits) (constant : ℕ) : PortMachine Id bits where
  State view := ℕ × machine.State view
  initial view input := (0,machine.initial view input)
  send view state port := if machine.done view state.2 then none else machine.send view state.2 port
  update view state inbox := (state.1+1,
    if machine.done view state.2 then state.2 else machine.update view state.2 inbox)
  done view state := machine.done view state.2 && decide (constant*(machine.output view state.2).shared.R ≤ state.1)
  output view state := machine.output view state.2

section Interpretation

variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

def rawView (v : Id) : RawView Id := ⟨v,(view G v).neighbors.card⟩

/-- Port wiring belongs to the network interpreter, not to node code. -/
def portEquiv (v : Id) : Fin (rawView G v).ports ≃ Port (view G v) :=
  ((view G v).neighbors.orderIsoOfFin rfl).toEquiv

def neighbor (v : Id) (port : Fin (rawView G v).ports) : Id := (portEquiv G v port).val

def backPort (v : Id) (port : Fin (rawView G v).ports) : Fin (rawView G (neighbor G v port)).ports :=
  (portEquiv G (neighbor G v port)).symm (reversePort G v (portEquiv G v port))

abbrev MachineState {bits : ℕ} (machine : PortMachine Id bits) := ∀ v, machine.State (rawView G v)

def sendAt {bits : ℕ} (machine : PortMachine Id bits) (state : MachineState G machine)
    (v : Id) (port : Fin (rawView G v).ports) : Option ℕ :=
  if machine.done (rawView G v) (state v) then none else machine.send (rawView G v) (state v) port

def machineInbox {bits : ℕ} (machine : PortMachine Id bits) (state : MachineState G machine)
    (v : Id) (port : Fin (rawView G v).ports) : Option ℕ :=
  sendAt G machine state (neighbor G v port) (backPort G v port)

def step {bits : ℕ} (machine : PortMachine Id bits) (state : MachineState G machine) : MachineState G machine :=
  fun v => if machine.done (rawView G v) (state v) then state v
    else machine.update (rawView G v) (state v) (machineInbox G machine state v)

def inputAt {bits k : ℕ} (source : Id) (payload : Fin k → Packet bits) (v : Id) : RawInput bits :=
  if v = source then some (List.ofFn payload) else none

def initialState {bits k : ℕ} (machine : PortMachine Id bits) (source : Id) (payload : Fin k → Packet bits) :
    MachineState G machine :=
  fun v => machine.initial (rawView G v) (inputAt source payload v)

def run {bits k : ℕ} (machine : PortMachine Id bits) (source : Id) (payload : Fin k → Packet bits) :
    ℕ → MachineState G machine
  | 0 => initialState G machine source payload
  | t+1 => step G machine (run machine source payload t)

abbrev WireRound := DirectedEdge G → Option ℕ

def wireRound {bits : ℕ} (machine : PortMachine Id bits) (state : MachineState G machine) : WireRound G :=
  fun edge => sendAt G machine state edge.val.1
    ((portEquiv G edge.val.1).symm ⟨edge.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge.property⟩⟩)

def transcript {bits k : ℕ} (machine : PortMachine Id bits) (source : Id) (payload : Fin k → Packet bits) :
    ℕ → List (WireRound G)
  | 0 => []
  | t+1 => transcript machine source payload t ++ [wireRound G machine (run G machine source payload t)]

theorem transcript_length {bits k : ℕ} (machine : PortMachine Id bits) (source : Id)
    (payload : Fin k → Packet bits) (t : ℕ) : (transcript G machine source payload t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [transcript,List.length_append,List.length_singleton,ih]

omit [DecidableRel G.Adj] in
noncomputable def canonicalShared (source : Id) (k : ℕ) : Shared := by
  classical
  exact ⟨Fintype.card Id,GraphData.radius G source,k,
    @SimpleGraph.degree Id G source (@SimpleGraph.neighborSetFintype Id G ‹Fintype Id›
      (fun _ _ => Classical.propDecidable _) source)⟩

noncomputable def canonical {bits k : ℕ} (source : Id) (payload : Fin k → Packet bits) (v : Id) : Learned Id bits where
  shared := canonicalShared G source k
  depth := G.dist source v
  neighbors := (view G v).neighbors
  input := inputAt source payload v

def Specification {bits : ℕ} (machine : PortMachine Id bits) (ids : Id ↪ ℕ)
    (idExponent packetExponent roundConstant bitConstant : ℕ) : Prop :=
  ∀ (graph : SimpleGraph Id) (adj : DecidableRel graph.Adj) (source : Id) (k : ℕ)
    (payload : Fin k → Packet bits), letI := adj;
    graph.Connected → 2 ≤ Fintype.card Id → 0 < k →
    (∀ v, ids v ≤ (Fintype.card Id)^idExponent) → k ≤ (Fintype.card Id)^packetExponent →
    ∃ time : ℕ,
      time ≤ roundConstant * GraphData.radius graph source ∧
      (∀ v, machine.done (rawView graph v) (run graph machine source payload time v) = true) ∧
      (∀ v, machine.output (rawView graph v) (run graph machine source payload time v) = canonical graph source payload v) ∧
      (∀ t < time, ∀ v (port : Fin (rawView graph v).ports) word,
        sendAt graph machine (run graph machine source payload t) v port = some word →
          word < 2^(bitConstant*(1+idExponent+packetExponent)*Nat.clog 2 (Fintype.card Id)))

theorem run_frozen {bits k : ℕ} (machine : PortMachine Id bits) (source : Id)
    (payload : Fin k → Packet bits) (time : ℕ)
    (hdone : ∀ v, machine.done (rawView G v) (run G machine source payload time v) = true)
    (extra : ℕ) : run G machine source payload (time+extra) = run G machine source payload time := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      rw [Nat.add_succ,run,ih]
      funext v
      simp only [step,hdone,if_true]

theorem run_node_frozen {bits k : ℕ} (machine : PortMachine Id bits) (source : Id)
    (payload : Fin k → Packet bits) (time : ℕ) (v : Id)
    (hdone : machine.done (rawView G v) (run G machine source payload time v) = true)
    (extra : ℕ) : run G machine source payload (time+extra) v = run G machine source payload time v := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      rw [Nat.add_succ,run]
      simp only [step,ih,hdone,if_true]

theorem output_when_done {bits k : ℕ} (machine : PortMachine Id bits) (source : Id)
    (payload : Fin k → Packet bits) (finish : ℕ)
    (hdone : ∀ v, machine.done (rawView G v) (run G machine source payload finish v) = true)
    (houtput : ∀ v, machine.output (rawView G v) (run G machine source payload finish v) = canonical G source payload v)
    (time : ℕ) (v : Id)
    (hv : machine.done (rawView G v) (run G machine source payload time v) = true) :
    machine.output (rawView G v) (run G machine source payload time v) = canonical G source payload v := by
  by_cases ht : time ≤ finish
  · have heq := run_node_frozen G machine source payload time v hv (finish-time)
    rw [Nat.add_sub_of_le ht] at heq
    rw [← heq]
    exact houtput v
  · have ht' : finish ≤ time := by omega
    have heq := run_node_frozen G machine source payload finish v (hdone v) (time-finish)
    rw [Nat.add_sub_of_le ht'] at heq
    rw [heq]
    exact houtput v

theorem clocked_sendAt {bits : ℕ} (machine : PortMachine Id bits) (constant : ℕ)
    (state : MachineState G (clocked machine constant)) (v : Id) (port : Fin (rawView G v).ports) :
    sendAt G (clocked machine constant) state v port =
      sendAt G machine (fun v => (state v).2) v port := by
  cases hd : machine.done (rawView G v) (state v).2 <;> simp [sendAt,clocked,hd]

theorem clocked_inbox {bits : ℕ} (machine : PortMachine Id bits) (constant : ℕ)
    (state : MachineState G (clocked machine constant)) (v : Id) :
    machineInbox G (clocked machine constant) state v =
      machineInbox G machine (fun v => (state v).2) v := by
  funext port
  exact clocked_sendAt G machine constant state _ _

theorem clocked_run {bits k : ℕ} (machine : PortMachine Id bits) (constant : ℕ) (source : Id)
    (payload : Fin k → Packet bits) (R : ℕ)
    (hmeta : ∀ time v, machine.done (rawView G v) (run G machine source payload time v) = true →
      (machine.output (rawView G v) (run G machine source payload time v)).shared.R = R)
    (time : ℕ) (htime : time ≤ constant*R) :
    run G (clocked machine constant) source payload time = fun v => (time,run G machine source payload time v) := by
  induction time with
  | zero => rfl
  | succ time ih =>
      have hprev := ih (by omega)
      rw [run,hprev]
      funext v
      have hnot : (clocked machine constant).done (rawView G v)
          (time,run G machine source payload time v) = false := by
        cases hd : machine.done (rawView G v) (run G machine source payload time v) with
        | false => simp [clocked,hd]
        | true =>
            simp only [clocked,hd,hmeta time v hd,Bool.true_and,decide_eq_false_iff_not]
            omega
      simp only [step,hnot,Bool.false_eq_true,if_false]
      change (time+1,if machine.done (rawView G v) (run G machine source payload time v) then
        run G machine source payload time v else machine.update (rawView G v)
          (run G machine source payload time v)
          (machineInbox G (clocked machine constant) (fun v => (time,run G machine source payload time v)) v)) = _
      rw [clocked_inbox]
      rfl

theorem wireRound_silent {bits : ℕ} (machine : PortMachine Id bits) (state : MachineState G machine)
    (hdone : ∀ v, machine.done (rawView G v) (state v) = true) :
    wireRound G machine state = fun _ => none := by
  funext edge
  simp only [wireRound,sendAt,hdone,if_true]

theorem transcript_after_done {bits k : ℕ} (machine : PortMachine Id bits) (source : Id)
    (payload : Fin k → Packet bits) (time : ℕ)
    (hdone : ∀ v, machine.done (rawView G v) (run G machine source payload time v) = true)
    (extra : ℕ) :
    transcript G machine source payload (time+extra) =
      transcript G machine source payload time ++ List.replicate extra (fun _ => none) := by
  induction extra with
  | zero => simp only [Nat.add_zero,List.replicate_zero,List.append_nil]
  | succ extra ih =>
      rw [Nat.add_succ,transcript,ih,run_frozen G machine source payload time hdone,
        wireRound_silent G machine _ hdone]
      simp only [List.replicate_add,List.replicate_one,List.append_assoc]

end Interpretation

/-- The external standard-BFS fact is supplied once, before any graph or
finite vertex enumeration. It contains no claim about the new optimizer,
phases, runtime approximation, or payload delivery algorithm. -/
structure BFSReference (Id : Type u) [LinearOrder Id] (bits idExponent packetExponent : ℕ) (ids : Id ↪ ℕ) where
  machine : PortMachine Id bits
  roundConstant : ℕ
  bitConstant : ℕ
  round_pos : 0 < roundConstant
  correct : ∀ [Fintype Id], Specification machine ids idExponent packetExponent roundConstant bitConstant

/-- The constants are fixed before vertex types, identifier assignments,
packet widths, finite instances, and graphs. This is the uniform cited
reference needed by a single asymptotic theorem. -/
structure UniformBFSReference (idExponent packetExponent : ℕ) where
  roundConstant : ℕ
  bitConstant : ℕ
  round_pos : 0 < roundConstant
  machine : ∀ (Id : Type u) [LinearOrder Id] (bits : ℕ) (ids : Id ↪ ℕ), PortMachine Id bits
  correct : ∀ (Id : Type u) [LinearOrder Id] (bits : ℕ) (ids : Id ↪ ℕ) [Fintype Id],
    Specification (machine Id bits ids) ids idExponent packetExponent roundConstant bitConstant

def UniformBFSReference.at {idExponent packetExponent : ℕ}
    (reference : UniformBFSReference.{u} idExponent packetExponent)
    (Id : Type u) [LinearOrder Id] (bits : ℕ) (ids : Id ↪ ℕ) :
    BFSReference Id bits idExponent packetExponent ids where
  machine := reference.machine Id bits ids
  roundConstant := reference.roundConstant
  bitConstant := reference.bitConstant
  round_pos := reference.round_pos
  correct := reference.correct Id bits ids

/-- Each node can calculate the same padding from its learned radius and
its own elapsed startup clock. -/
def localPadding (roundConstant : ℕ) (learned : Shared) (elapsed : ℕ) : ℕ :=
  roundConstant*learned.R-elapsed

theorem padded_time (roundConstant : ℕ) (learned : Shared) (elapsed : ℕ)
    (hbound : elapsed ≤ roundConstant*learned.R) :
    elapsed+localPadding roundConstant learned elapsed = roundConstant*learned.R :=
  Nat.add_sub_of_le hbound

def Shared.Valid (shared : Shared) : Prop :=
  2 ≤ shared.n ∧ 0 < shared.R ∧ shared.R ≤ shared.n-1 ∧ 0 < shared.k ∧
    0 < shared.degree ∧ shared.degree ≤ shared.n-1

instance (shared : Shared) : Decidable shared.Valid := inferInstanceAs (Decidable
  (2 ≤ shared.n ∧ 0 < shared.R ∧ shared.R ≤ shared.n-1 ∧ 0 < shared.k ∧
    0 < shared.degree ∧ shared.degree ≤ shared.n-1))

def Shared.toData (shared : Shared) (hvalid : shared.Valid) : RunParameters.Data where
  n := shared.n
  R := shared.R
  k := shared.k
  degree := shared.degree
  n_large := hvalid.1
  radius_pos := hvalid.2.1
  radius_bound := hvalid.2.2.1
  packets_pos := hvalid.2.2.2.1
  degree_pos := hvalid.2.2.2.2.1
  degree_bound := hvalid.2.2.2.2.2

/-- Decode only the packet list held locally at startup. Other nodes retain
none; a mismatching list length is rejected by a decidable local check. -/
def decodeInput {bits : ℕ} (k : ℕ) (input : RawInput bits) : Option (Fin k → Packet bits) :=
  input.bind (fun values => if h : values.length = k then
    some (fun p => values[p.val]'(by omega)) else none)

@[simp] theorem decodeInput_none {bits : ℕ} (k : ℕ) :
    decodeInput k (none : RawInput bits) = none := rfl

@[simp] theorem decodeInput_ofFn {bits k : ℕ} (payload : Fin k → Packet bits) :
    decodeInput k (some (List.ofFn payload)) = some payload := by
  simp [decodeInput]

def learnedView {Id : Type u} {bits : ℕ} (raw : RawView Id) (learned : Learned Id bits) : View Id :=
  ⟨raw.self,learned.neighbors⟩

/-- A typed continuation selected using common learned integers. Its local
initializer receives only this node's learned record, not a graph. -/
structure Continuation (Id : Type u) (bits : ℕ) where
  State : View Id → Type u
  code : Program Id State State
  initial : ∀ view, Learned Id bits → State view

section Continuation

variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable {bits idExponent packetExponent : ℕ} {ids : Id ↪ ℕ}

noncomputable def continuation (shared : Shared) (hvalid : shared.Valid)
    (a bfs : ℕ) (hid : ∀ v, ids v ≤ shared.n^idExponent) : Continuation Id bits where
  State := ControlLoop.Memory (NodeAttempt.State Id shared.k bits)
  code := NodeProtocol.program (shared.toData hvalid) a bfs bits idExponent ids hid
  initial view learned := NodeProtocol.initial (shared.toData hvalid) bfs bits view
    learned.depth (decodeInput shared.k learned.input)

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem canonical_valid (source : Id) (k : ℕ) (hG : G.Connected)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card Id) : (canonicalShared G source k).Valid := by
  let data := GraphData.data G hG source k hk hn
  have hd : (canonicalShared G source k).degree = data.degree := rfl
  exact ⟨data.n_large,data.radius_pos,data.radius_bound,data.packets_pos,
    hd.symm ▸ data.degree_pos,hd.symm ▸ data.degree_bound⟩

theorem canonical_toData (source : Id) (k : ℕ) (hG : G.Connected)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card Id) :
    (canonicalShared G source k).toData (canonical_valid G source k hG hk hn) =
      GraphData.data G hG source k hk hn := rfl

theorem learnedView_canonical {k : ℕ} (source : Id) (payload : Fin k → Packet bits) (v : Id) :
    learnedView (rawView G v) (canonical G source payload v) = view G v := rfl

theorem input_canonical {k : ℕ} (source : Id) (payload : Fin k → Packet bits) (v : Id) :
    decodeInput k (canonical G source payload v).input =
      if v = source then some payload else none := by
  by_cases hv : v = source <;> simp [canonical,inputAt,hv]

theorem continuation_initial {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card Id) (a bfs : ℕ)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) (v : Id) :
    (continuation (bits := bits) (canonicalShared G source k) (canonical_valid G source k hG hk hn)
      a bfs hid).initial (view G v) (canonical G source payload v) =
      NodeProtocol.initial (GraphData.data G hG source k hk hn) bfs bits (view G v)
        (G.dist source v) (if v = source then some payload else none) := by
  simp only [continuation]
  rw [input_canonical]
  rfl

theorem continuation_code {k : ℕ} (source : Id) (hG : G.Connected)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card Id) (a bfs : ℕ)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) :
    (continuation (bits := bits) (canonicalShared G source k) (canonical_valid G source k hG hk hn)
      a bfs hid).code =
      NodeProtocol.program (GraphData.data G hG source k hk hn) a bfs bits idExponent ids hid := by
  simp only [continuation]
  rfl

theorem padded_BFS (reference : BFSReference Id bits idExponent packetExponent ids)
    (source : Id) (k : ℕ) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card Id) (hk : 0 < k)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent)
    (hpackets : k ≤ (Fintype.card Id)^packetExponent) :
    (∀ v, reference.machine.done (rawView G v)
      (run G reference.machine source payload (reference.roundConstant*GraphData.radius G source) v) = true) ∧
    (∀ v, reference.machine.output (rawView G v)
      (run G reference.machine source payload (reference.roundConstant*GraphData.radius G source) v) =
        canonical G source payload v) ∧
    (transcript G reference.machine source payload (reference.roundConstant*GraphData.radius G source)).length =
      reference.roundConstant*GraphData.radius G source ∧
    (∀ t < reference.roundConstant*GraphData.radius G source, ∀ v (port : Fin (rawView G v).ports) word,
      sendAt G reference.machine (run G reference.machine source payload t) v port = some word →
        word < 2^(reference.bitConstant*(1+idExponent+packetExponent)*Nat.clog 2 (Fintype.card Id))) := by
  obtain ⟨time,hbound,hdone,houtput,hbits⟩ := reference.correct G inferInstance source k payload hG hn hk hid hpackets
  have hfrozen : run G reference.machine source payload (reference.roundConstant*GraphData.radius G source) =
      run G reference.machine source payload time := by
    have h := run_frozen G reference.machine source payload time hdone
      (reference.roundConstant*GraphData.radius G source-time)
    simpa only [Nat.add_sub_of_le hbound] using h
  refine ⟨?_,?_,transcript_length G reference.machine source payload _,?_⟩
  · intro v
    rw [hfrozen]
    exact hdone v
  · intro v
    rw [hfrozen]
    exact houtput v
  · intro t ht v port word hsend
    by_cases hsmall : t < time
    · exact hbits t hsmall v port word hsend
    · have horder : time ≤ t := by omega
      have hf : run G reference.machine source payload t = run G reference.machine source payload time := by
        have h := run_frozen G reference.machine source payload time hdone (t-time)
        simpa only [Nat.add_sub_of_le horder] using h
      simp only [hf,sendAt,hdone,if_true] at hsend
      cases hsend

/-- The local clock wrapper, not an externally imposed graph-dependent
delay, causes all nodes to return at exactly the common budget C R. -/
theorem synchronized_BFS (reference : BFSReference Id bits idExponent packetExponent ids)
    (source : Id) (k : ℕ) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card Id) (hk : 0 < k)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent)
    (hpackets : k ≤ (Fintype.card Id)^packetExponent) :
    (∀ t < reference.roundConstant*GraphData.radius G source, ∀ v,
      (clocked reference.machine reference.roundConstant).done (rawView G v)
        (run G (clocked reference.machine reference.roundConstant) source payload t v) = false) ∧
    (∀ v, (clocked reference.machine reference.roundConstant).done (rawView G v)
      (run G (clocked reference.machine reference.roundConstant) source payload
        (reference.roundConstant*GraphData.radius G source) v) = true) ∧
    (∀ v, (clocked reference.machine reference.roundConstant).output (rawView G v)
      (run G (clocked reference.machine reference.roundConstant) source payload
        (reference.roundConstant*GraphData.radius G source) v) = canonical G source payload v) ∧
    (transcript G (clocked reference.machine reference.roundConstant) source payload
      (reference.roundConstant*GraphData.radius G source)).length =
        reference.roundConstant*GraphData.radius G source ∧
    (∀ t < reference.roundConstant*GraphData.radius G source, ∀ v (port : Fin (rawView G v).ports) word,
      sendAt G (clocked reference.machine reference.roundConstant)
        (run G (clocked reference.machine reference.roundConstant) source payload t) v port = some word →
        word < 2^(reference.bitConstant*(1+idExponent+packetExponent)*Nat.clog 2 (Fintype.card Id))) := by
  obtain ⟨hdone,houtput,_hlen,hbits⟩ := padded_BFS G reference source k payload hG hn hk hid hpackets
  have hmeta (time : ℕ) (v : Id)
      (hv : reference.machine.done (rawView G v) (run G reference.machine source payload time v) = true) :
      (reference.machine.output (rawView G v) (run G reference.machine source payload time v)).shared.R =
        GraphData.radius G source :=
    congrArg (fun learned => learned.shared.R)
      (output_when_done G reference.machine source payload _ hdone houtput time v hv)
  have hrun := clocked_run G reference.machine reference.roundConstant source payload (GraphData.radius G source) hmeta
  refine ⟨?_,?_,?_,transcript_length G _ source payload _,?_⟩
  · intro time ht v
    rw [hrun time ht.le]
    cases hv : reference.machine.done (rawView G v) (run G reference.machine source payload time v) with
    | false => simp [clocked,hv]
    | true =>
        simp only [clocked,hv,hmeta time v hv,Bool.true_and,decide_eq_false_iff_not]
        omega
  · intro v
    rw [hrun _ (le_refl _)]
    simp only [clocked,hdone,houtput,canonical,canonicalShared,le_refl,decide_true,Bool.and_self]
  · intro v
    rw [hrun _ (le_refl _)]
    exact houtput v
  · intro time ht v port word hsend
    rw [hrun time ht.le,clocked_sendAt] at hsend
    exact hbits time ht v port word hsend

theorem continuation_congr (left right : Shared) (heq : left = right)
    (hl : left.Valid) (hr : right.Valid) (a bfs : ℕ)
    (hidLeft : ∀ v, ids v ≤ left.n^idExponent) (hidRight : ∀ v, ids v ≤ right.n^idExponent) :
    continuation (bits := bits) left hl a bfs hidLeft = continuation right hr a bfs hidRight := by
  cases heq
  rfl

/-- Every node selects the same continuation using its own actual learned
metadata. The equality is of entire typed programs and their initializers. -/
theorem synchronized_selection (reference : BFSReference Id bits idExponent packetExponent ids)
    (source : Id) (k : ℕ) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card Id) (hk : 0 < k)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent)
    (hpackets : k ≤ (Fintype.card Id)^packetExponent) (a : ℕ) (v : Id)
    (hvalid : ((clocked reference.machine reference.roundConstant).output (rawView G v)
      (run G (clocked reference.machine reference.roundConstant) source payload
        (reference.roundConstant*GraphData.radius G source) v)).shared.Valid)
    (hlocalIds : ∀ w, ids w ≤
      ((clocked reference.machine reference.roundConstant).output (rawView G v)
        (run G (clocked reference.machine reference.roundConstant) source payload
          (reference.roundConstant*GraphData.radius G source) v)).shared.n^idExponent) :
    continuation
      ((clocked reference.machine reference.roundConstant).output (rawView G v)
        (run G (clocked reference.machine reference.roundConstant) source payload
          (reference.roundConstant*GraphData.radius G source) v)).shared
      hvalid a reference.roundConstant hlocalIds =
    continuation (bits := bits) (canonicalShared G source k) (canonical_valid G source k hG hk hn)
      a reference.roundConstant hid := by
  have hout := (synchronized_BFS G reference source k payload hG hn hk hid hpackets).2.2.1 v
  apply continuation_congr
  exact congrArg Learned.shared hout

/-- After the same local bind, the only local initializer is exactly the
proved post-BFS controller initializer, with its own depth and source input. -/
theorem synchronized_initial (reference : BFSReference Id bits idExponent packetExponent ids)
    (source : Id) (k : ℕ) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card Id) (hk : 0 < k)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent)
    (hpackets : k ≤ (Fintype.card Id)^packetExponent) (a : ℕ) (v : Id) :
    (continuation (bits := bits) (canonicalShared G source k) (canonical_valid G source k hG hk hn)
      a reference.roundConstant hid).initial (view G v)
      ((clocked reference.machine reference.roundConstant).output (rawView G v)
        (run G (clocked reference.machine reference.roundConstant) source payload
          (reference.roundConstant*GraphData.radius G source) v)) =
      NodeProtocol.initial (GraphData.data G hG source k hk hn) reference.roundConstant bits (view G v)
        (G.dist source v) (if v = source then some payload else none) := by
  rw [(synchronized_BFS G reference source k payload hG hn hk hid hpackets).2.2.1 v]
  exact continuation_initial G source payload hG hk hn a reference.roundConstant hid v

end Continuation

/-- The complete graph-independent bind syntax: raw singleton return, the
uniform clocked standard-BFS machine, then the explicit local continuation.
It contains no graph, topology, source vertex, packet count, or n. -/
structure UniformProgram (idExponent packetExponent : ℕ) where
  reference : UniformBFSReference.{u} idExponent packetExponent
  accuracy : ℕ

def UniformProgram.start {idExponent packetExponent : ℕ}
    (program : UniformProgram.{u} idExponent packetExponent)
    (Id : Type u) [LinearOrder Id] (bits : ℕ) (ids : Id ↪ ℕ) : PortMachine Id bits :=
  clocked (program.reference.machine Id bits ids) program.reference.roundConstant

/-- The first local instruction is an actual branch on the known port count.
The singleton returns its input without executing the BFS machine. -/
def UniformProgram.startOrReturn {idExponent packetExponent : ℕ}
    (program : UniformProgram.{u} idExponent packetExponent)
    {Id : Type u} [LinearOrder Id] {bits : ℕ} (ids : Id ↪ ℕ)
    (view : RawView Id) (input : RawInput bits) :
    RawInput bits ⊕ (program.start Id bits ids).State view :=
  if view.ports = 0 then Sum.inl input
  else Sum.inr ((program.start Id bits ids).initial view input)

noncomputable def UniformProgram.select {idExponent packetExponent : ℕ}
    (program : UniformProgram.{u} idExponent packetExponent)
    {Id : Type u} [Fintype Id] [LinearOrder Id] {bits : ℕ} (ids : Id ↪ ℕ)
    (learned : Shared) (hvalid : learned.Valid) (hid : ∀ v, ids v ≤ learned.n^idExponent) : Continuation Id bits :=
  continuation learned hvalid program.accuracy program.reference.roundConstant hid

section Bind

variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {bits idExponent packetExponent : ℕ}
variable (program : UniformProgram.{u} idExponent packetExponent) (ids : Id ↪ ℕ)

def UniformProgram.learned {k : ℕ} (source : Id) (payload : Fin k → Packet bits) (time : ℕ) (v : Id) :
    Learned Id bits :=
  (program.start Id bits ids).output (rawView G v) (run G (program.start Id bits ids) source payload time v)

def UniformProgram.BindReady {k : ℕ} (source : Id) (payload : Fin k → Packet bits) (time : ℕ) (shared : Shared) : Prop :=
  ∀ v, (program.start Id bits ids).done (rawView G v)
      (run G (program.start Id bits ids) source payload time v) = true ∧
    (program.learned G ids source payload time v).shared = shared ∧
    learnedView (rawView G v) (program.learned G ids source payload time v) = view G v

/-- The continuation initializer reads actual returned metadata separately
at every node. A common shared value only fixes the dependent state type. -/
noncomputable def UniformProgram.bindState {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (time : ℕ) (shared : Shared) (hvalid : shared.Valid) (hid : ∀ v, ids v ≤ shared.n^idExponent) :
    Global G (program.select (bits := bits) ids shared hvalid hid).State :=
  fun v => (program.select ids shared hvalid hid).initial (view G v) (program.learned G ids source payload time v)

noncomputable def UniformProgram.bindEval {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (time : ℕ) (shared : Shared) (hvalid : shared.Valid) (hid : ∀ v, ids v ≤ shared.n^idExponent)
    (choices : (program.select (bits := bits) ids shared hvalid hid).code.Choices) :
    Global G (program.select (bits := bits) ids shared hvalid hid).State :=
  (program.select ids shared hvalid hid).code.eval G (program.bindState G ids source payload time shared hvalid hid) choices

noncomputable def UniformProgram.bindLaw {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (time : ℕ) (shared : Shared) (hvalid : shared.Valid) (hid : ∀ v, ids v ≤ shared.n^idExponent) :=
  (program.select (bits := bits) ids shared hvalid hid).code.law G
    (program.bindState G ids source payload time shared hvalid hid)

def eraseRound (entry : RoundTranscript G) : WireRound G := fun edge => (entry.2 edge).map Fin.val

/-- Literal concatenation of the actual startup wire trace and the actual
selected continuation's wire trace. No communication schedule is assumed. -/
noncomputable def UniformProgram.bindTranscript {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (time : ℕ) (shared : Shared) (hvalid : shared.Valid) (hid : ∀ v, ids v ≤ shared.n^idExponent)
    (choices : (program.select (bits := bits) ids shared hvalid hid).code.Choices) : List (WireRound G) :=
  transcript G (program.start Id bits ids) source payload time ++
    ((program.select ids shared hvalid hid).code.transcript G
      (program.bindState G ids source payload time shared hvalid hid) choices).map (eraseRound G)

theorem bindTranscript_length {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (time : ℕ) (shared : Shared) (hvalid : shared.Valid) (hid : ∀ v, ids v ≤ shared.n^idExponent)
    (choices : (program.select (bits := bits) ids shared hvalid hid).code.Choices) :
    (program.bindTranscript G ids source payload time shared hvalid hid choices).length =
      time+(program.select (bits := bits) ids shared hvalid hid).code.rounds := by
  simp only [UniformProgram.bindTranscript,List.length_append,List.length_map,
    transcript_length,Program.transcript_length]

theorem bindReady_at {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card Id)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) (hpackets : k ≤ (Fintype.card Id)^packetExponent) :
    program.BindReady G ids source payload (program.reference.roundConstant*GraphData.radius G source)
      (canonicalShared G source k) := by
  have hs := synchronized_BFS G (program.reference.at Id bits ids) source k payload hG hn hk hid hpackets
  intro v
  refine ⟨hs.2.1 v,?_,?_⟩
  · exact congrArg Learned.shared (hs.2.2.1 v)
  · have hout := hs.2.2.1 v
    exact (congrArg (learnedView (rawView G v)) hout).trans (learnedView_canonical G source payload v)

theorem bindState_canonical {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card Id)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) (hpackets : k ≤ (Fintype.card Id)^packetExponent) :
    program.bindState G ids source payload (program.reference.roundConstant*GraphData.radius G source)
      (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid =
      (fun v => NodeProtocol.initial (GraphData.data G hG source k hk hn) program.reference.roundConstant bits (view G v)
        (G.dist source v) (if v = source then some payload else none)) := by
  funext v
  exact synchronized_initial G (program.reference.at Id bits ids) source k payload hG hn hk hid hpackets program.accuracy v

def castChoices {S T : View Id → Type u} {left right : Program Id S T}
    (hcode : left = right) (choices : left.Choices) : right.Choices := hcode ▸ choices

theorem eval_castChoices {S T : View Id → Type u} {left right : Program Id S T}
    (hcode : left = right) (state : Global G S) (choices : left.Choices) :
    left.eval G state choices = right.eval G state (castChoices hcode choices) := by
  cases hcode
  rfl

theorem law_castChoices {S T : View Id → Type u} {left right : Program Id S T}
    (hcode : left = right) (state : Global G S) (choices : left.Choices) :
    (left.law G state).weight choices = (right.law G state).weight (castChoices hcode choices) := by
  cases hcode
  rfl

theorem transcript_castChoices {S T : View Id → Type u} {left right : Program Id S T}
    (hcode : left = right) (state : Global G S) (choices : left.Choices) :
    left.transcript G state choices = right.transcript G state (castChoices hcode choices) := by
  cases hcode
  rfl

set_option maxHeartbeats 600000 in
/-- Exact execution, choice-weight, and physical-wire refinement of the
uniform local startup/bind to the proved post-BFS controller. -/
theorem bind_refines {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card Id)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) (hpackets : k ≤ (Fintype.card Id)^packetExponent)
    (choices : (program.select (bits := bits) ids (canonicalShared G source k)
      (canonical_valid G source k hG hk hn) hid).code.Choices) :
    ∃ postChoices : (NodeProtocol.program (GraphData.data G hG source k hk hn)
        program.accuracy program.reference.roundConstant bits idExponent ids hid).Choices,
      program.bindEval G ids source payload (program.reference.roundConstant*GraphData.radius G source)
        (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid choices =
        (NodeProtocol.program (GraphData.data G hG source k hk hn) program.accuracy
          program.reference.roundConstant bits idExponent ids hid).eval G
          (fun v => NodeProtocol.initial (GraphData.data G hG source k hk hn) program.reference.roundConstant bits
            (view G v) (G.dist source v) (if v = source then some payload else none)) postChoices ∧
      (program.bindLaw G ids source payload (program.reference.roundConstant*GraphData.radius G source)
        (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid).weight choices =
        ((NodeProtocol.program (GraphData.data G hG source k hk hn) program.accuracy
          program.reference.roundConstant bits idExponent ids hid).law G
          (fun v => NodeProtocol.initial (GraphData.data G hG source k hk hn) program.reference.roundConstant bits
            (view G v) (G.dist source v) (if v = source then some payload else none))).weight postChoices ∧
      program.bindTranscript G ids source payload (program.reference.roundConstant*GraphData.radius G source)
        (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid choices =
        transcript G (program.start Id bits ids) source payload (program.reference.roundConstant*GraphData.radius G source) ++
          ((NodeProtocol.program (GraphData.data G hG source k hk hn) program.accuracy
            program.reference.roundConstant bits idExponent ids hid).transcript G
            (fun v => NodeProtocol.initial (GraphData.data G hG source k hk hn) program.reference.roundConstant bits
              (view G v) (G.dist source v) (if v = source then some payload else none)) postChoices).map (eraseRound G) := by
  have hcode := continuation_code (ids := ids) (bits := bits) G source hG hk hn program.accuracy program.reference.roundConstant hid
  refine ⟨castChoices hcode choices,?_,?_,?_⟩
  · unfold UniformProgram.bindEval
    rw [bindState_canonical G program ids source payload hG hk hn hid hpackets]
    exact eval_castChoices G hcode _ choices
  · unfold UniformProgram.bindLaw
    rw [bindState_canonical G program ids source payload hG hk hn hid hpackets]
    exact law_castChoices G hcode _ choices
  · unfold UniformProgram.bindTranscript
    rw [bindState_canonical G program ids source payload hG hk hn hid hpackets]
    exact congrArg (fun entries =>
      transcript G (program.start Id bits ids) source payload
        (program.reference.roundConstant*GraphData.radius G source) ++ entries.map (eraseRound G))
      (transcript_castChoices G hcode _ choices)

theorem bind_expect {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card Id)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) (hpackets : k ≤ (Fintype.card Id)^packetExponent)
    (f : Global G (ControlLoop.Memory (NodeAttempt.State Id k bits)) → ℝ) :
    (program.bindLaw G ids source payload (program.reference.roundConstant*GraphData.radius G source)
      (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid).expect
      (fun choices => f (program.bindEval G ids source payload
        (program.reference.roundConstant*GraphData.radius G source)
        (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid choices)) =
      (NodeProtocol.program (GraphData.data G hG source k hk hn) program.accuracy
        program.reference.roundConstant bits idExponent ids hid).expect G
        (fun v => NodeProtocol.initial (GraphData.data G hG source k hk hn) program.reference.roundConstant bits
          (view G v) (G.dist source v) (if v = source then some payload else none)) f := by
  change (program.select (bits := bits) ids (canonicalShared G source k)
    (canonical_valid G source k hG hk hn) hid).code.expect G
      (program.bindState G ids source payload (program.reference.roundConstant*GraphData.radius G source)
        (canonicalShared G source k) (canonical_valid G source k hG hk hn) hid) f = _
  rw [bindState_canonical G program ids source payload hG hk hn hid hpackets]
  exact congrArg (fun code => code.expect G
      (fun v => NodeProtocol.initial (GraphData.data G hG source k hk hn) program.reference.roundConstant bits
        (view G v) (G.dist source v) (if v = source then some payload else none)) f)
    (continuation_code (ids := ids) (bits := bits) G source hG hk hn program.accuracy program.reference.roundConstant hid)

theorem erased_word_bound {S T : View Id → Type u} (code : Program Id S T)
    (state : Global G S) (choices : code.Choices) (entry : RoundTranscript G)
    (hentry : entry ∈ code.transcript G state choices) (edge : DirectedEdge G) (word : ℕ)
    (hword : eraseRound G entry edge = some word) : word < 2^code.maxBits := by
  have hbits := Program.transcript_bits G code state choices entry hentry
  obtain ⟨value,hvalue,hval⟩ := Option.map_eq_some_iff.mp hword
  have hpow : 2^entry.1 ≤ 2^code.maxBits := Nat.pow_le_pow_right (by decide) hbits
  exact hval ▸ value.isLt.trans_le hpow

theorem startup_transcript_words {width k : ℕ} (machine : PortMachine Id bits)
    (source : Id) (payload : Fin k → Packet bits) (time : ℕ)
    (hbits : ∀ t < time, ∀ v (port : Fin (rawView G v).ports) word,
      sendAt G machine (run G machine source payload t) v port = some word → word < 2^width)
    (entry : WireRound G) (hentry : entry ∈ transcript G machine source payload time)
    (edge : DirectedEdge G) (word : ℕ) (hword : entry edge = some word) : word < 2^width := by
  induction time with
  | zero => simp only [transcript,List.not_mem_nil] at hentry
  | succ time ih =>
      rcases List.mem_append.mp hentry with hprev | hlast
      · exact ih (fun t ht => hbits t (by omega)) hprev
      · have heq := List.mem_singleton.mp hlast
        subst entry
        exact hbits time (by omega) edge.val.1 _ word hword

/-- Every actual word of the combined startup and continuation trace fits
the one selected link alphabet. -/
theorem bind_wire_bound {k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hG : G.Connected) (hk : 0 < k) (hn : 2 ≤ Fintype.card Id)
    (hid : ∀ v, ids v ≤ (Fintype.card Id)^idExponent) (hpackets : k ≤ (Fintype.card Id)^packetExponent)
    (choices : (program.select (bits := bits) ids (canonicalShared G source k)
      (canonical_valid G source k hG hk hn) hid).code.Choices)
    (width : ℕ)
    (hbfs : program.reference.bitConstant*(1+idExponent+packetExponent)*Nat.clog 2 (Fintype.card Id) ≤ width)
    (hpost : (program.select (bits := bits) ids (canonicalShared G source k)
      (canonical_valid G source k hG hk hn) hid).code.maxBits ≤ width)
    (entry : WireRound G)
    (hentry : entry ∈ program.bindTranscript G ids source payload
      (program.reference.roundConstant*GraphData.radius G source) (canonicalShared G source k)
      (canonical_valid G source k hG hk hn) hid choices)
    (edge : DirectedEdge G) (word : ℕ) (hword : entry edge = some word) : word < 2^width := by
  rcases List.mem_append.mp hentry with hstartup | htail
  · have hb := (synchronized_BFS G (program.reference.at Id bits ids) source k payload hG hn hk hid hpackets).2.2.2.2
    have hx := startup_transcript_words G (program.start Id bits ids) source payload _ hb entry hstartup edge word hword
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) hbfs)
  · obtain ⟨message,hmessage,rfl⟩ := List.mem_map.mp htail
    exact (erased_word_bound G _ _ choices message hmessage edge word hword).trans_le
      (Nat.pow_le_pow_right (by decide) hpost)

theorem append_physical_prefix {k : ℕ} (source : Id) (payload : Fin k → Packet bits) (time : ℕ)
    (post headTrace suffix : List (RoundTranscript G)) (hprefix : post = headTrace ++ suffix) :
    transcript G (program.start Id bits ids) source payload time ++ post.map (eraseRound G) =
      (transcript G (program.start Id bits ids) source payload time ++ headTrace.map (eraseRound G)) ++
        suffix.map (eraseRound G) := by
  simp only [hprefix,List.map_append,List.append_assoc]

theorem full_prefix_length {k : ℕ} (source : Id) (payload : Fin k → Packet bits) (time elapsed : ℕ)
    (headTrace : List (RoundTranscript G)) (helapsed : elapsed = time+headTrace.length) :
    (transcript G (program.start Id bits ids) source payload time ++ headTrace.map (eraseRound G)).length = elapsed := by
  simp only [List.length_append,List.length_map,transcript_length]
  exact helapsed.symm

end Bind

/-- Immediate completion uses only absence of incident ports and the
packet list already held at the source. -/
def singletonReturn {Id : Type u} {bits : ℕ} (view : RawView Id) (input : RawInput bits) : RawInput bits :=
  if view.ports = 0 then input else none

section Singleton

variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem singleton_ports (source : Id) (hn : Fintype.card Id = 1) (v : Id) : (rawView G v).ports = 0 := by
  change (view G v).neighbors.card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have heq : w = v := (GraphData.singleton_all_equal source hn w).trans
    (GraphData.singleton_all_equal source hn v).symm
  subst w
  exact G.irrefl ((Finset.mem_filter.mp hw).2)

theorem singleton_return {bits k : ℕ} (source : Id) (payload : Fin k → Packet bits)
    (hn : Fintype.card Id = 1) (v : Id) :
    singletonReturn (rawView G v) (inputAt source payload v) = some (List.ofFn payload) := by
  rw [GraphData.singleton_all_equal source hn v]
  simp [singletonReturn,singleton_ports G source hn source,inputAt]

theorem connected_ports_positive (hG : G.Connected) (hn : 2 ≤ Fintype.card Id) (v : Id) :
    0 < (rawView G v).ports := by
  letI : Nontrivial Id := (Fintype.one_lt_card_iff_nontrivial).mp (by omega)
  obtain ⟨w,hw⟩ := NetworkMatrix.connected_neighbors G hG v
  exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩

theorem nonsingleton_continues {bits : ℕ} (hG : G.Connected) (hn : 2 ≤ Fintype.card Id)
    (v : Id) (input : RawInput bits) : singletonReturn (rawView G v) input = none := by
  simp only [singletonReturn,ne_of_gt (connected_ports_positive G hG hn v),if_false]

theorem singleton_startOrReturn {bits k idExponent packetExponent : ℕ}
    (program : UniformProgram.{u} idExponent packetExponent) (ids : Id ↪ ℕ)
    (source : Id) (payload : Fin k → Packet bits) (hn : Fintype.card Id = 1) (v : Id) :
    program.startOrReturn ids (rawView G v) (inputAt source payload v) =
      Sum.inl (some (List.ofFn payload)) := by
  rw [GraphData.singleton_all_equal source hn v]
  simp [UniformProgram.startOrReturn,singleton_ports G source hn source,inputAt]

theorem nonsingleton_startOrReturn {bits k idExponent packetExponent : ℕ}
    (program : UniformProgram.{u} idExponent packetExponent) (ids : Id ↪ ℕ)
    (source : Id) (payload : Fin k → Packet bits) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card Id) (v : Id) :
    program.startOrReturn ids (rawView G v) (inputAt source payload v) =
      Sum.inr (initialState G (program.start Id bits ids) source payload v) := by
  simp only [UniformProgram.startOrReturn,ne_of_gt (connected_ports_positive G hG hn v),if_false]
  rfl

end Singleton

end Congest.Bootstrap
