import Congest.NodePhase
import Congest.NodeFallback
import Congest.ControlLoop

/-!
# One complete distributed attempt

The same local core is used for every guess. It stores the immutable source
input and BFS depth, payload buffers, current membership, and a stack of
locally installed route tables. Construction pushes a table after each
phase; delivery pops the tables in reverse order. The global check is the
proved one-bit flooding program. Failed attempts skip delivery, and the
deterministic fallback uses the same local core.
-/

namespace Congest.NodeAttempt

open NetworkProgram NetworkProgram.Program NodePayload
universe u

structure Memory (Id : Type u) (k payloadBits : ℕ) (view : View Id) where
  input : Option (Fin k → Value payloadBits)
  depth : ℕ
  source : Bool
  known : Fin k → Option (Value payloadBits)
  member : Bool
  tables : List (Port view → List Record)
  failed : Bool

abbrev State (Id : Type u) (k payloadBits : ℕ) := Memory Id k payloadBits

def initial {Id : Type u} (k payloadBits : ℕ) (view : View Id)
    (depth : ℕ) (input : Option (Fin k → Value payloadBits)) : State Id k payloadBits view where
  input := input
  depth := depth
  source := input.isSome
  known p := input.map (fun values => values p)
  member := true
  tables := []
  failed := false

def reset {Id : Type u} {k payloadBits : ℕ} :
    Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  .local (fun _ memory => {memory with member := true, tables := [], failed := false})

variable {Id : Type u} [Fintype Id] [LinearOrder Id]

def phaseInput {k payloadBits : ℕ} (_view : View Id) (memory : State Id k payloadBits _view) :
    NodePhase.Status Id := ⟨memory.member,memory.source⟩

def phaseOutput {k payloadBits r : ℕ} (code : NodePhase.Token Id r → ℕ)
    (_view : View Id) (memory : State Id k payloadBits _view) (phase : NodePhase.Memory Id r) :
    State Id k payloadBits _view :=
  {memory with
    member := (NodePhase.nextStatus phase).member
    tables := (fun port => PhaseInstallation.records code (NodePhase.installation code phase) port.val) ::
      memory.tables}

noncomputable def constructionPhase (n r H R k payloadBits bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^bits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits)) :
    Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  focus phaseInput (phaseOutput code)
    (NodePhase.concrete n r H R bits tagBits hn hr hrn encode tagEncode)

def check (k payloadBits R : ℕ) : Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  focus (fun _ memory => ⟨memory.member && !memory.source⟩)
    (fun _ memory result => {memory with failed := result.down}) (BooleanFlood.program Id R)

def deliveryInput {k payloadBits : ℕ} (cap : ℕ) (view : View Id)
    (memory : State Id k payloadBits view) : NodePayload.NodeState Id k payloadBits view where
  records := memory.tables.headD (fun _ => [])
  cap := cap
  clock := 0
  known := memory.known

def deliveryOutput {k payloadBits : ℕ} (view : View Id) (memory : State Id k payloadBits view)
    (result : NodePayload.NodeState Id k payloadBits view) : State Id k payloadBits view :=
  {memory with known := result.known, tables := memory.tables.tail}

def deliveryPhase (k payloadBits cap duration : ℕ) :
    Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  focus (deliveryInput cap) deliveryOutput (NodePayload.run k payloadBits duration)

def guardedDelivery (k payloadBits cap duration count : ℕ) :
    Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  focus (fun _ memory => (memory.failed,memory)) (fun _ _ result => result.2)
    (freeze ((deliveryPhase k payloadBits cap duration).iterate count))

noncomputable def program (a n r H R guess k payloadBits bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^bits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits)) :
    Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  reset.seq
    (((constructionPhase n r H R k payloadBits bits tagBits hn hr hrn code encode tagEncode).iterate
      (Parameters.phases a n)).seq
      ((check k payloadBits R).seq
        (guardedDelivery k payloadBits (Parameters.cap n)
          (Parameters.deliveryRounds n H guess) (Parameters.phases a n))))

def success {k payloadBits : ℕ} (_view : View Id) (memory : State Id k payloadBits _view) : Bool :=
  !memory.failed

def fallback (k payloadBits R : ℕ) : Program Id (State Id k payloadBits) (State Id k payloadBits) :=
  focus (fun _ memory => (⟨memory.depth,memory.input⟩ : NodeFallback.Seed k payloadBits))
    (fun _ memory result => {memory with known := result.known, failed := false, tables := []})
    (NodeFallback.program k payloadBits R)

theorem constructionPhase_rounds (n r H R k payloadBits bits tagBits : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n) (hH : 0 < H)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^bits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits)) :
    (constructionPhase n r H R k payloadBits bits tagBits (by omega) hr hrn code encode tagEncode).rounds ≤
      Parameters.buildRounds n R H := by
  rw [constructionPhase,focus_rounds]
  exact NodePhase.concrete_round_bound n r H R bits tagBits hn hr hrn hH encode tagEncode

theorem guardedDelivery_rounds (k payloadBits cap duration count : ℕ) :
    (guardedDelivery (Id := Id) k payloadBits cap duration count).rounds = count*duration := by
  simp only [guardedDelivery,focus_rounds,freeze_rounds,iterate_rounds,deliveryPhase,
    NodePayload.run_rounds]

theorem program_round_bound (a n r H R guess k payloadBits bits tagBits : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n) (hH : 0 < H)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^bits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits)) :
    (program a n r H R guess k payloadBits bits tagBits (by omega) hr hrn code encode tagEncode).rounds ≤
      Parameters.attemptRounds a n R H guess := by
  have hc := constructionPhase_rounds n r H R k payloadBits bits tagBits hn hr hrn hH code encode tagEncode
  have hm := Nat.mul_le_mul_left (Parameters.phases a n) hc
  simp only [program,rounds,reset,iterate_rounds,check,focus_rounds,BooleanFlood.rounds,
    guardedDelivery_rounds,Nat.zero_add]
  unfold Parameters.attemptRounds
  nlinarith

theorem program_bits (a n r H R guess k payloadBits bits tagBits bound : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n)
    (hoptimizer : 111*Nat.clog 2 n ≤ bound) (htoken : bits ≤ bound) (htag : tagBits ≤ bound)
    (hbool : 1 ≤ bound) (hpayload : Nat.clog 2 k+payloadBits ≤ bound)
    (code : NodePhase.Token Id r → ℕ) (encode : NodePhase.Token Id r ↪ Fin (2^bits))
    (tagEncode : (NodePhase.Token Id r × NodePhase.Tag r) ↪ Fin (2^tagBits)) :
    (program a n r H R guess k payloadBits bits tagBits (by omega) hr hrn code encode tagEncode).maxBits ≤ bound := by
  have hphase : (constructionPhase n r H R k payloadBits bits tagBits (by omega) hr hrn
      code encode tagEncode).maxBits ≤ bound := by
    rw [constructionPhase,focus_bits]
    exact (NodePhase.concrete_bits n r H R bits tagBits hn hr hrn encode tagEncode).trans
      (max_le (max_le hoptimizer htoken) (max_le htag hbool))
  have hbuild := (iterate_bits _ (Parameters.phases a n)).trans hphase
  have hcheck : (check (Id := Id) k payloadBits R).maxBits ≤ bound := by
    rw [check,focus_bits]
    exact (BooleanFlood.bits R).trans hbool
  have hdelivery : (guardedDelivery (Id := Id) k payloadBits (Parameters.cap n)
      (Parameters.deliveryRounds n H guess) (Parameters.phases a n)).maxBits ≤ bound := by
    rw [guardedDelivery,focus_bits,freeze_bits]
    apply (iterate_bits _ _).trans
    rw [deliveryPhase,focus_bits]
    exact (NodePayload.run_bits k payloadBits _).trans hpayload
  simp only [program,maxBits,reset,Nat.zero_max]
  exact max_le hbuild (max_le hcheck hdelivery)

theorem fallback_rounds (k payloadBits R : ℕ) :
    (fallback (Id := Id) k payloadBits R).rounds = R+k := by
  rw [fallback,focus_rounds,NodeFallback.rounds]

theorem fallback_bits (k payloadBits R : ℕ) :
    (fallback (Id := Id) k payloadBits R).maxBits ≤ Nat.clog 2 k+payloadBits := by
  rw [fallback,focus_bits]
  exact NodeFallback.bits_bound k payloadBits R

end Congest.NodeAttempt
