import Congest.LocalPointerProgram
import Congest.LocalTaggedProgram

/-! Local pointer forwarding with metadata, refined to the same routes. -/

namespace Congest.LocalTaggedPointerProgram

open NetworkProgram NetworkProgram.Program LocalTokenRefinement Finset

universe u
variable {Id Token Data : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

structure Memory (Id Token Data : Type u) where
  pointer : Token → Option Id
  tagged : LocalTaggedProgram.Memory Id Token Data

abbrev Frame (Id Token Data : Type u) : View Id → Type u := fun _ => Memory Id Token Data

def select (_view : View Id) (memory : Memory Id Token Data) : Memory Id Token Data :=
  { memory with tagged := { memory.tagged with transport := { memory.tagged.transport with
    chosen := fun i => if i ∈ memory.tagged.transport.resident then memory.pointer i else none } } }

def body (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    Program Id (Frame Id Token Data) (Frame Id Token Data) :=
  (Program.local select).seq
    (focus (fun _ memory => memory.tagged) (fun _ memory tagged => { memory with tagged := tagged })
      (LocalTaggedProgram.batch B bits encode))

def run (B bits T : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    Program Id (Frame Id Token Data) (Frame Id Token Data) := (body B bits encode).iterate T

def forget (memory : Memory Id Token Data) : LocalPointerProgram.Memory Id Token :=
  ⟨memory.pointer,memory.tagged.transport⟩

def stripSlots (bits tagBits : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits)) : (B : ℕ) →
    ((Program.exchange (Token × Data) tagBits tagEncode
      (LocalTaggedProgram.slotRound (Id := Id))).iterate B).Choices →
    ((Program.exchange Token bits encode (LocalWalkProgram.slotRound (Id := Id))).iterate B).Choices
  | 0, _ => PUnit.unit
  | B+1, choices => ⟨stripSlots bits tagBits encode tagEncode B choices.1,PUnit.unit⟩

def stripBatch (B bits tagBits : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (choices : (LocalTaggedProgram.batch (Id := Id) B tagBits tagEncode).Choices) :
    (LocalWalkProgram.batch (Id := Id) B bits encode).Choices :=
  ⟨PUnit.unit,⟨stripSlots bits tagBits encode tagEncode B choices.2.1,PUnit.unit⟩⟩

def taggedChoices (B tagBits : ℕ) (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (choices : (body (Id := Id) B tagBits tagEncode).Choices) :
    (LocalTaggedProgram.batch (Id := Id) B tagBits tagEncode).Choices :=
  unframeChoices (Frame Id Token Data) (LocalTaggedProgram.batch B tagBits tagEncode) choices.2.2.1

def stripBody (B bits tagBits : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (choices : (body (Id := Id) B tagBits tagEncode).Choices) :
    (LocalPointerProgram.body (Id := Id) B bits encode).Choices :=
  ⟨PUnit.unit,⟨PUnit.unit,⟨frameChoices (LocalPointerProgram.Frame Id Token)
    (LocalWalkProgram.batch B bits encode)
      (stripBatch B bits tagBits encode tagEncode (taggedChoices B tagBits tagEncode choices)),
    PUnit.unit⟩⟩⟩

def stripRun (B bits tagBits : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits)) : (T : ℕ) →
    (run (Id := Id) B tagBits T tagEncode).Choices →
    (LocalPointerProgram.run (Id := Id) B bits T encode).Choices
  | 0, _ => PUnit.unit
  | T+1, choices =>
      ⟨stripRun B bits tagBits encode tagEncode T choices.1,
        stripBody B bits tagBits encode tagEncode choices.2⟩

theorem body_rounds (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    (body (Id := Id) B bits encode).rounds = B := by
  simp [body,rounds,focus_rounds,LocalTaggedProgram.batch_rounds]

theorem run_rounds (B bits T : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    (run (Id := Id) B bits T encode).rounds = T*B := by
  rw [run,iterate_rounds,body_rounds]

theorem run_bits (B bits T : ℕ) (encode : (Token × Data) ↪ Fin (2^bits)) :
    (run (Id := Id) B bits T encode).maxBits ≤ bits := by
  apply (iterate_bits _ _).trans
  simpa [body,maxBits,focus_bits] using LocalTaggedProgram.batch_bits (Id := Id) B bits encode

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem batch_transport (B bits tagBits : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (node : Global G (LocalTaggedProgram.Frame Id Token Data))
    (choices : (LocalTaggedProgram.batch (Id := Id) B tagBits tagEncode).Choices) :
    (fun v => ((LocalTaggedProgram.batch B tagBits tagEncode).eval G node choices v).transport) =
      (LocalWalkProgram.batch B bits encode).eval G (fun v => (node v).transport)
        (stripBatch B bits tagBits encode tagEncode choices) := by
  rw [LocalTaggedProgram.batch_eval,LocalWalkProgram.batch_eval]
  funext v
  change LocalWalkProgram.finish (view G v)
    ((LocalTaggedProgram.slotRun G (fun u => LocalTaggedProgram.prepare B (view G u) (node u)) B v).transport) = _
  rw [congrFun (LocalTaggedProgram.slotRun_transport G
    (fun u => LocalTaggedProgram.prepare B (view G u) (node u)) B) v]
  rfl

theorem body_tagged (B bits : ℕ) (encode : (Token × Data) ↪ Fin (2^bits))
    (node : Global G (Frame Id Token Data)) (choices : (body B bits encode).Choices) :
    (fun v => ((body B bits encode).eval G node choices v).tagged) =
      (LocalTaggedProgram.batch B bits encode).eval G
        (fun v => (select (view G v) (node v)).tagged) (taggedChoices B bits encode choices) := by
  simp only [body,eval_seq,eval_local,eval_focus]
  rfl

theorem body_forget (B bits tagBits : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (node : Global G (Frame Id Token Data)) (choices : (body B tagBits tagEncode).Choices) :
    (fun v => forget ((body B tagBits tagEncode).eval G node choices v)) =
      (LocalPointerProgram.body B bits encode).eval G (fun v => forget (node v))
        (stripBody B bits tagBits encode tagEncode choices) := by
  have htransport := batch_transport G B bits tagBits encode tagEncode
    (fun v => (select (view G v) (node v)).tagged) (taggedChoices B tagBits tagEncode choices)
  funext v
  apply LocalPointerProgram.Memory.ext
  · simp only [body,LocalPointerProgram.body,eval_seq,eval_local,eval_focus,forget,select,
      LocalPointerProgram.select]
  · have h := congrFun htransport v
    simp only [body,LocalPointerProgram.body,eval_seq,eval_local,eval_focus,forget,select,
      LocalPointerProgram.select,stripBody,LocalPointerProgram.batchChoices,unframe_frameChoices]
    exact h

theorem run_forget (B bits tagBits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (node : Global G (Frame Id Token Data)) (choices : (run B tagBits T tagEncode).Choices) :
    (fun v => forget ((run B tagBits T tagEncode).eval G node choices v)) =
      (LocalPointerProgram.run B bits T encode).eval G (fun v => forget (node v))
        (stripRun B bits tagBits encode tagEncode T choices) := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change (fun v => forget ((body B tagBits tagEncode).eval G
        ((run B tagBits T tagEncode).eval G node choices.1) choices.2 v)) = _
      rw [body_forget,ih]
      rfl

theorem run_metadata (B bits T : ℕ) (encode : (Token × Data) ↪ Fin (2^bits))
    (node : Global G (Frame Id Token Data)) (choices : (run B bits T encode).Choices)
    (metadata : Token → Data)
    (hinitial : ∀ v i, i ∈ (node v).tagged.transport.resident ∨ i ∈ (node v).tagged.transport.seen →
      (node v).tagged.value i = metadata i) :
    ∀ v i, i ∈ ((run B bits T encode).eval G node choices v).tagged.transport.resident ∨
      i ∈ ((run B bits T encode).eval G node choices v).tagged.transport.seen →
      ((run B bits T encode).eval G node choices v).tagged.value i = metadata i := by
  induction T with
  | zero => exact hinitial
  | succ T ih =>
      have hm := ih choices.1
      have h := LocalTaggedProgram.batch_metadata_preserved G B bits encode
        (fun v => (select (view G v) ((run B bits T encode).eval G node choices.1 v)).tagged)
        (taggedChoices B bits encode choices.2) metadata hm
      intro v i hi
      have he := congrFun (body_tagged G B bits encode
        ((run B bits T encode).eval G node choices.1) choices.2) v
      change i ∈ ((body B bits encode).eval G ((run B bits T encode).eval G node choices.1)
        choices.2 v).tagged.transport.resident ∨ i ∈ ((body B bits encode).eval G
          ((run B bits T encode).eval G node choices.1) choices.2 v).tagged.transport.seen at hi
      rw [he] at hi
      change ((body B bits encode).eval G ((run B bits T encode).eval G node choices.1)
        choices.2 v).tagged.value i = _
      rw [he]
      exact h v i hi

/-- The tagged program follows the same routes and installs exactly the
same physical records as identifier-only pointer forwarding. -/
theorem run_paths (B bits tagBits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (tagEncode : (Token × Data) ↪ Fin (2^tagBits))
    (active : Finset Token) (length : Token → ℕ) (position : Token → ℕ → Id)
    (node : Global G (Frame Id Token Data))
    (hinitial : Core (WalkExecution.initial (RouteExecution.start active position)) 0
      (fun v => (node v).tagged.transport))
    (hbound : ∀ e, (RouteExecution.edgeUsers active length position e).card ≤ B)
    (hphysical : ∀ i ∈ active, ∀ k < length i, G.Adj (position i k) (position i (k+1)))
    (hpointer : ∀ i ∈ active, ∀ k ≤ length i,
      (node (position i k)).pointer i =
        if k < length i then some (position i (k+1)) else none)
    (choices : (run (Id := Id) B tagBits T tagEncode).Choices) :
    Core (WalkExecution.capped B (RouteExecution.tape active length position)
      (RouteExecution.start active position) T) T
      (fun v => ((run B tagBits T tagEncode).eval G node choices v).tagged.transport) := by
  have h := LocalPointerProgram.run_paths G B bits T encode active length position
    (fun v => forget (node v)) hinitial hbound hphysical hpointer
    (stripRun B bits tagBits encode tagEncode T choices)
  rw [← run_forget G B bits tagBits T encode tagEncode node choices] at h
  exact h

end Congest.LocalTaggedPointerProgram
