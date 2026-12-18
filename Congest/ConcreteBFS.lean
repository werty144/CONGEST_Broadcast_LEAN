import Congest.Bootstrap
import Congest.ConcreteBFSCodec
import Mathlib.Tactic

/-!
An explicit port-local startup machine. It constructs a BFS parent tree,
echoes subtree counts and maximum depths, disseminates the source's
metadata, and releases nodes at a common local-clock deadline.
-/

namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
open scoped BigOperators

universe u

namespace Message

def shared (m : Message) : Shared := ⟨m.n,m.radius,m.packets,m.degree⟩

end Message

/-- The only identifier-valued memory is this node's unchanged own ID.
Discovered neighbor identifiers are stored as received natural words. -/
structure Memory (Id : Type u) (bits ports : ℕ) where
  own : Id
  input : RawInput bits
  clock : ℕ
  level : ℕ
  parent : Option (Fin ports)
  count : ℕ
  maximum : ℕ
  metadata : Shared
  seen : Finset ℕ

def emptyShared : Shared := ⟨0,0,0,0⟩

def initial {Id : Type u} {bits : ℕ} (view : RawView Id) (input : RawInput bits) :
    Memory Id bits view.ports :=
  ⟨view.self,input,0,(if input.isSome then 1 else 0),none,0,0,emptyShared,∅⟩

def outgoing {Id : Type u} {bits : ℕ} (ids : Id ↪ ℕ) (view : RawView Id)
    (state : Memory Id bits view.ports) (port : Fin view.ports) : Message :=
  ⟨ids view.self,state.level,(if state.parent = some port then 1 else 0),
    state.count,state.maximum,state.metadata.n,state.metadata.R,
    state.metadata.k,state.metadata.degree⟩

/-- Find the first local port satisfying a decidable predicate. -/
def firstPort {ports : ℕ} (predicate : Fin ports → Bool) : Option (Fin ports) :=
  (List.finRange ports).find? predicate

theorem firstPort_none {ports : ℕ} (predicate : Fin ports → Bool) :
    firstPort predicate = none ↔ ∀ p, predicate p = false := by
  simp [firstPort,List.find?_eq_none]

theorem firstPort_some {ports : ℕ} (predicate : Fin ports → Bool) {p : Fin ports}
    (hp : firstPort predicate = some p) : predicate p = true := by
  exact (List.find?_some hp)

def activate {ports : ℕ} (level : ℕ) (parent : Option (Fin ports))
    (inbox : Fin ports → Message) : ℕ × Option (Fin ports) :=
  if 0 < level then (level,parent)
  else match firstPort (fun p => decide (0 < (inbox p).level)) with
  | none => (0,none)
  | some p => ((inbox p).level+1,some p)

def echoReady {ports : ℕ} (level : ℕ) (inbox : Fin ports → Message) : Prop :=
  0 < level ∧ ∀ p, 0 < (inbox p).level ∧
    ((inbox p).parent = 1 → 0 < (inbox p).count)

instance {ports : ℕ} (level : ℕ) (inbox : Fin ports → Message) :
    Decidable (echoReady level inbox) := inferInstanceAs (Decidable
      (0 < level ∧ ∀ p, 0 < (inbox p).level ∧ ((inbox p).parent = 1 → 0 < (inbox p).count)))

def echo {ports : ℕ} (level count maximum : ℕ) (inbox : Fin ports → Message) : ℕ × ℕ :=
  if 0 < count then (count,maximum)
  else if echoReady level inbox then
    (1 + ∑ p, if (inbox p).parent = 1 then (inbox p).count else 0,
     max (level-1) (Finset.univ.sup (fun p => if (inbox p).parent = 1 then (inbox p).maximum else 0)))
  else (0,0)

def discover {Id : Type u} {bits : ℕ} (view : RawView Id)
    (state : Memory Id bits view.ports) (parent : Option (Fin view.ports))
    (count maximum : ℕ) (inbox : Fin view.ports → Message) : Shared :=
  if 0 < state.metadata.n then state.metadata
  else if state.input.isSome then
    if 0 < count then ⟨count,maximum,(state.input.getD []).length,view.ports⟩ else emptyShared
  else match parent with
    | none => emptyShared
    | some p => (inbox p).shared

def update {Id : Type u} {bits : ℕ} (view : RawView Id)
    (state : Memory Id bits view.ports) (wire : Fin view.ports → Option ℕ) :
    Memory Id bits view.ports :=
  let inbox := fun p => Message.fromWire (wire p)
  let activation := activate state.level state.parent inbox
  let result := echo activation.1 state.count state.maximum inbox
  ⟨state.own,state.input,state.clock+1,activation.1,activation.2,result.1,result.2,
    discover view state activation.2 result.1 result.2 inbox,
    Finset.univ.image (fun p => (inbox p).identifier)⟩

/-- Representation-only decoding of received numeric identifiers. The
machine's messages and transitions never perform this inverse operation. -/
noncomputable def decodeIdentifier {Id : Type u} (ids : Id ↪ ℕ) (fallback : Id) (word : ℕ) : Id := by
  classical
  exact if h : ∃ v, ids v = word then h.choose else fallback

@[simp] theorem decodeIdentifier_id {Id : Type u} (ids : Id ↪ ℕ) (fallback v : Id) :
    decodeIdentifier ids fallback (ids v) = v := by
  classical
  unfold decodeIdentifier
  split
  next h => exact ids.injective h.choose_spec
  next h => exact False.elim (h ⟨v,rfl⟩)

noncomputable def output {Id : Type u} [DecidableEq Id] {bits : ℕ} (ids : Id ↪ ℕ)
    (view : RawView Id) (state : Memory Id bits view.ports) : Learned Id bits where
  shared := state.metadata
  depth := state.level-1
  neighbors := state.seen.image (decodeIdentifier ids view.self)
  input := state.input

def finished {Id : Type u} {bits ports : ℕ} (state : Memory Id bits ports) : Bool :=
  decide (0 < state.metadata.n ∧ 8*state.metadata.R ≤ state.clock)

/-- The permanently running transducer used for invariants. -/
noncomputable def openMachine (Id : Type u) [LinearOrder Id] (bits : ℕ) (ids : Id ↪ ℕ) :
    PortMachine Id bits where
  State view := Memory Id bits view.ports
  initial := initial
  send view state port := some (outgoing ids view state port).encode
  update := update
  done _ _ := false
  output := output ids

/-- The actual machine stops only at the common metadata-certified deadline. -/
noncomputable def machine (Id : Type u) [LinearOrder Id] (bits : ℕ) (ids : Id ↪ ℕ) :
    PortMachine Id bits where
  State view := Memory Id bits view.ports
  initial := initial
  send view state port := some (outgoing ids view state port).encode
  update := update
  done _ state := finished state
  output := output ids

end Congest.ConcreteBFS
