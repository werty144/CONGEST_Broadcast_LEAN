import Congest.NodeCreation
import Congest.LocalTokenRandom
import Congest.PhaseInstallation
import Congest.BooleanFlood
import Congest.LocalPointerProgram
import Congest.LocalTaggedPointerProgram

/-!
# One graph-independent construction phase

This file assembles actual local programs: coloring, optimizer and final-flow
exchange, creation coins, capped random walks, a tree OR check, ACKs, and
tagged finalization. The only parameter representing a network primitive is
the standard tree OR program; every other instruction is explicitly given.
-/

namespace Congest.NodePhase

open NetworkProgram NetworkProgram.Program Sampling Finset

universe u

abbrev Token (Id : Type u) (r : ℕ) : Type u := Lex (Id × Fin r)
abbrev Tag (r : ℕ) : Type u := ULift.{u} (PhaseMetadata.KeepTag r)

def origin {Id : Type u} {r : ℕ} (i : Token Id r) : Id := (ofLex i).1
def trial {Id : Type u} {r : ℕ} (i : Token Id r) : Fin r := (ofLex i).2
def token {Id : Type u} {r : ℕ} (v : Id) (j : Fin r) : Token Id r := toLex (v,j)

structure Status (Id : Type u) : Type u where
  member : Bool
  source : Bool

structure Colors (Id : Type u) : Type u where
  status : Status Id
  red : Bool
  blue : Bool

abbrev Input (Id : Type u) : View Id → Type u := fun _ => Status Id
abbrev Colored (Id : Type u) : View Id → Type u := fun _ => Colors Id

def recolor {Id : Type u} (status : Status Id) (coin : Bool) : Colors Id where
  status := status
  red := status.member && !status.source && coin
  blue := status.source || (status.member && !coin)

noncomputable def colorLaw : Distribution (ULift.{u} Bool) :=
  (Distribution.bernoulli (1/2) (by norm_num) (by norm_num)).map ULift.up

noncomputable def colorProgram (Id : Type u) : Program Id (Input Id) (Colored Id) :=
  .draw (ULift.{u} Bool) inferInstance
    { law := fun _ _ => colorLaw
      update := fun _ state coin => recolor state coin.down }

def seed (Id : Type u) (n r H : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (view : View Id) (colors : Colors Id) : NodeOptimizer.NodeState Id n view :=
  (NodeOptimizerSetup.Seed.mk r H hn hr hrn colors.blue colors.red).frame (Port view)

def flowProgram (Id : Type u) (n r H : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n) :
    Program Id (Colored Id) (fun view => Colors Id × NodeFlow.State Id n view) :=
  (Program.local (fun view colors => (colors, seed Id n r H hn hr hrn view colors))).seq
    (frame (Colored Id) (NodeFlow.program Id n H))

variable {Id : Type u} [Fintype Id] [LinearOrder Id]

def emptyWalk {I : Type u} [DecidableEq I] (resident : Finset I) :
    LocalWalkProgram.Memory Id I where
  resident := resident
  chosen := fun _ => none
  seen := resident
  previous := fun _ => none
  users := fun _ => ∅
  arrivals := fun _ => ∅
  overflow := false
  slot := 0
  round := 0
  stamp := fun i => if i ∈ resident then some 0 else none

structure Memory (Id : Type u) [Fintype Id] (r : ℕ) : Type u where
  colors : Colors Id
  sample : LocalTokenRandom.Memory Id (Token Id r)
  ack : LocalWalkProgram.Memory Id (Token Id r)
  keep : LocalTaggedProgram.Memory Id (Token Id r) (Tag r)
  accepted : Bool
  removed : Bool

abbrev State (Id : Type u) [Fintype Id] (r : ℕ) : View Id → Type u := fun _ => Memory Id r

def born {r : ℕ} (view : View Id) (red : Bool) (coins : Fin r → ULift.{u} Bool) :
    Finset (Token Id r) :=
  if red then (univ.filter (fun j => (coins j).down = true)).image (token view.self) else ∅

noncomputable def creationDraw (n r : ℕ) :
    LocalDraw (fun view => Colors Id × NodeFlow.State Id n view) (State Id r)
      (Fin r → ULift.{u} Bool) where
  law := fun _ state => Distribution.independent (fun _ : Fin r =>
    (state.2.creationLaw r).map ULift.up)
  update := fun view state coins =>
    { colors := state.1
      sample :=
        { blue := state.1.blue
          policy := state.2.idLaw view
          stopped := ∅
          walk := emptyWalk (born view state.1.red coins) }
      ack := emptyWalk ∅
      keep :=
        { transport := emptyWalk ∅
          value := fun _ => ⟨(0,0)⟩
          received := fun _ _ => none }
      accepted := false
      removed := false }

noncomputable def creationProgram (n r : ℕ) :
    Program Id (fun view => Colors Id × NodeFlow.State Id n view) (State Id r) :=
  .draw (Fin r → ULift.{u} Bool) inferInstance (creationDraw n r)

noncomputable def sampling (r B bits T : ℕ) (encode : Token Id r ↪ Fin (2^bits)) :
    Program Id (State Id r) (State Id r) :=
  focus (fun _ state => state.sample) (fun _ state sample => { state with sample := sample })
    (LocalTokenRandom.run B bits T encode)

def localReject {r : ℕ} (B : ℕ) (view : View Id) (memory : Memory Id r) : ULift.{u} Bool :=
  ⟨memory.sample.walk.overflow ||
    decide (∃ w ∈ view.neighbors, B < (memory.sample.walk.users w).card)⟩

abbrev CheckFrame (Id : Type u) : View Id → Type u := fun _ => ULift.{u} Bool

def check {r : ℕ} (B : ℕ)
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id)) : Program Id (State Id r) (State Id r) :=
  focus (localReject B) (fun _ memory rejected => { memory with accepted := !rejected.down }) treeOr

def initializeAck {r : ℕ} (_view : View Id) (memory : Memory Id r) : Memory Id r :=
  { memory with
    ack := emptyWalk (if memory.accepted && memory.colors.blue
      then memory.sample.walk.resident else ∅) }

def ackChoose {r : ℕ} (_view : View Id) (memory : Memory Id r) : Memory Id r :=
  { memory with ack := { memory.ack with chosen := fun i =>
      if i ∈ memory.ack.resident then memory.sample.walk.previous i else none } }

def ackBody (r B bits : ℕ) (encode : Token Id r ↪ Fin (2^bits)) :
    Program Id (State Id r) (State Id r) :=
  (Program.local ackChoose).seq
    (focus (fun _ memory => memory.ack) (fun _ memory ack => { memory with ack := ack })
      (LocalWalkProgram.batch B bits encode))

def acknowledgements (r B bits T : ℕ) (encode : Token Id r ↪ Fin (2^bits)) :
    Program Id (State Id r) (State Id r) :=
  (Program.local initializeAck).seq
    (focus (fun _ memory => (⟨memory.sample.walk.previous,memory.ack⟩ :
        LocalPointerProgram.Memory Id (Token Id r)))
      (fun _ memory result => { memory with ack := result.walk })
      (LocalPointerProgram.run B bits T encode))

def localSuccesses {r : ℕ} (view : View Id) (memory : Memory Id r) : Finset (Fin r) :=
  (memory.ack.resident.filter (fun i => origin i = view.self)).image trial

def remove {r : ℕ} (view : View Id) (memory : Memory Id r) : Bool :=
  memory.accepted && memory.colors.red && decide (r ≤ 16 * (localSuccesses view memory).card)

def initializeKeep {r : ℕ} (view : View Id) (memory : Memory Id r) : Memory Id r :=
  { memory with
    removed := remove view memory
    keep :=
      { transport := emptyWalk
          (if remove view memory then memory.ack.resident.filter (fun i => origin i = view.self) else ∅)
        value := fun i => ⟨PhaseMetadata.localTag (localSuccesses view memory) (trial i)⟩
        received := fun _ _ => none } }

def keepChoose {r : ℕ} (_view : View Id) (memory : Memory Id r) : Memory Id r :=
  { memory with keep := { memory.keep with transport := { memory.keep.transport with
      chosen := fun i => if i ∈ memory.keep.transport.resident then memory.ack.previous i else none } } }

def keepBody (r B bits : ℕ) (encode : (Token Id r × Tag r) ↪ Fin (2^bits)) :
    Program Id (State Id r) (State Id r) :=
  (Program.local keepChoose).seq
    (focus (fun _ memory => memory.keep) (fun _ memory keep => { memory with keep := keep })
      (LocalTaggedProgram.batch B bits encode))

def finalization (r B bits T : ℕ) (encode : (Token Id r × Tag r) ↪ Fin (2^bits)) :
    Program Id (State Id r) (State Id r) :=
  (Program.local initializeKeep).seq
    (focus (fun _ memory => (⟨memory.ack.previous,memory.keep⟩ :
        LocalTaggedPointerProgram.Memory Id (Token Id r) (Tag r)))
      (fun _ memory result => { memory with keep := result.tagged })
      (LocalTaggedPointerProgram.run B bits T encode))

/-- All data consumed here was received or computed at this node. -/
def installation {r : ℕ} (code : Token Id r → ℕ) (memory : Memory Id r) :
    PhaseInstallation.Memory Id (Token Id r) r where
  kept := memory.keep.transport.seen
  toward := memory.sample.walk.previous
  hop i := (memory.ack.stamp i).getD 0
  tag i := (memory.keep.value i).down
  edgeIds w := (memory.keep.transport.users w).image code

def nextStatus {r : ℕ} (memory : Memory Id r) : Status Id :=
  { memory.colors.status with member := memory.colors.status.member && !memory.removed }

/-- The complete construction phase, with its standard tree primitive
supplied as actual code rather than a global-state constructor. -/
noncomputable def program (n r H B bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id)) :
    Program Id (Input Id) (State Id r) :=
  (colorProgram Id).seq
    ((flowProgram Id n r H hn hr hrn).seq
      ((creationProgram n r).seq
        ((sampling r B bits (8*H) encode).seq
          ((check B treeOr).seq
            ((acknowledgements r B bits (8*H) encode).seq
              (finalization r B tagBits (8*H) tagEncode))))))

theorem program_rounds (n r H B bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id)) :
    (program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).rounds =
      (NodeFlow.program Id n H).rounds + 24*H*B + treeOr.rounds := by
  simp only [program, rounds, colorProgram, creationProgram, flowProgram, frame_rounds,
    sampling, focus_rounds, LocalTokenRandom.run_rounds, check, acknowledgements,
    finalization, iterate_rounds, LocalPointerProgram.run_rounds,
    LocalTaggedPointerProgram.run_rounds]
  ring

theorem program_round_bound (n r H R bits tagBits : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n) (hH : 0 < H)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id)) (hcheck : treeOr.rounds ≤ 2*R) :
    (program n r H (Parameters.cap n) bits tagBits (by omega) hr hrn encode tagEncode treeOr).rounds ≤
      Parameters.buildRounds n R H := by
  rw [program_rounds]
  have hflow := NodeFlow.program_round_bound Id hn hH
  unfold Parameters.buildRounds
  omega

theorem sampling_bits (r B bits T : ℕ) (encode : Token Id r ↪ Fin (2^bits)) :
    (sampling r B bits T encode).maxBits ≤ bits := by
  rw [sampling,focus_bits]
  exact LocalTokenRandom.run_bits B bits T encode

theorem acknowledgements_bits (r B bits T : ℕ) (encode : Token Id r ↪ Fin (2^bits)) :
    (acknowledgements r B bits T encode).maxBits ≤ bits := by
  simp only [acknowledgements,maxBits,Nat.zero_max,focus_bits,LocalPointerProgram.run]
  apply (iterate_bits _ _).trans
  simpa only [LocalPointerProgram.body,maxBits,focus_bits,Nat.zero_max] using
    LocalWalkProgram.batch_bits (Id := Id) B bits encode

theorem finalization_bits (r B bits T : ℕ)
    (encode : (Token Id r × Tag r) ↪ Fin (2^bits)) :
    (finalization r B bits T encode).maxBits ≤ bits := by
  simp only [finalization,maxBits,Nat.zero_max,focus_bits]
  exact LocalTaggedPointerProgram.run_bits B bits T encode

theorem program_bits (n r H B bits tagBits : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id)) :
    (program n r H B bits tagBits (by omega) hr hrn encode tagEncode treeOr).maxBits ≤
      max (max (111*Nat.clog 2 n) bits) (max tagBits treeOr.maxBits) := by
  have hflow := NodeFlow.program_bit_bound Id (H := H) hn
  have hs := sampling_bits r B bits (8*H) encode
  have ha := acknowledgements_bits r B bits (8*H) encode
  have hk := finalization_bits r B tagBits (8*H) tagEncode
  simp only [program,maxBits,colorProgram,flowProgram,frame_bits,creationProgram,
    check,focus_bits,Nat.zero_max]
  omega

/-- This phase is entirely specified by graph-independent local recipes.
The common radius bound is learned during setup and determines the duration
of ordinary one-bit neighbor flooding. -/
noncomputable def concrete (n r H R bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits)) :
    Program Id (Input Id) (State Id r) :=
  program n r H (Parameters.cap n) bits tagBits hn hr hrn encode tagEncode
    (BooleanFlood.program Id R)

theorem concrete_round_bound (n r H R bits tagBits : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n) (hH : 0 < H)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits)) :
    (concrete n r H R bits tagBits (by omega) hr hrn encode tagEncode).rounds ≤
      Parameters.buildRounds n R H :=
  program_round_bound n r H R bits tagBits hn hr hrn hH encode tagEncode _
    (le_of_eq (BooleanFlood.rounds R))

theorem concrete_bits (n r H R bits tagBits : ℕ)
    (hn : 2 ≤ n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits)) :
    (concrete n r H R bits tagBits (by omega) hr hrn encode tagEncode).maxBits ≤
      max (max (111*Nat.clog 2 n) bits) (max tagBits 1) := by
  have h := program_bits n r H (Parameters.cap n) bits tagBits hn hr hrn encode tagEncode
    (BooleanFlood.program Id R)
  exact h.trans (max_le_max le_rfl (max_le_max le_rfl (BooleanFlood.bits R)))

end Congest.NodePhase
