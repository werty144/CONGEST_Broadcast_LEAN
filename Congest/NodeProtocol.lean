import Congest.NodeAttempt
import Congest.NodeEncoding
import Congest.Asymptotics

/-!
# The complete post-BFS protocol

This is one family of local source programs, parameterized by common learned
integers and the original numeric identifier representation. It contains no
graph argument. It tries geometric guesses and includes an unconditional
deterministic fallback. Each attempt has an exact padded budget; the actual
wire alphabets and the deterministic worst-case bound are proved below.
-/

namespace Congest.NodeProtocol

open NetworkProgram NodeAttempt ControlLoop
universe u

variable {Id : Type u} [Fintype Id] [LinearOrder Id]

def guess (data : RunParameters.Data) (j : ℕ) : ℕ := Doubling.guess data.initial j

theorem initial_le_guess (data : RunParameters.Data) (j : ℕ) : data.initial ≤ guess data j :=
  Doubling.guess_monotone data.initial (Nat.zero_le j)

def last (data : RunParameters.Data) : ℕ :=
  Doubling.firstAtLeast data.initial data.fallback data.initial_pos

def budget (data : RunParameters.Data) (a bfs : ℕ) : ℕ := (bfs+1)*Parameters.budget a data.n
def charge (data : RunParameters.Data) (a bfs j : ℕ) : ℕ := budget data a bfs*guess data j

theorem budget_pos (data : RunParameters.Data) (a bfs : ℕ) : 0 < budget data a bfs := by
  have h := Parameters.logSize_pos data.n_large
  unfold budget Parameters.budget
  positivity

theorem initialization_bound (data : RunParameters.Data) (a bfs : ℕ) :
    bfs*data.R ≤ budget data a bfs*data.initial := by
  have hb : 1 ≤ Parameters.budget a data.n := by
    have h := Parameters.logSize_pos data.n_large
    change 0 < Parameters.budget a data.n
    unfold Parameters.budget
    positivity
  have hR : data.R ≤ data.initial := le_max_left _ _
  unfold budget
  exact Nat.mul_le_mul (by nlinarith : bfs ≤ (bfs+1)*Parameters.budget a data.n) hR

noncomputable def body (data : RunParameters.Data) (a payloadBits exponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^exponent) (j : ℕ) :
    Program Id (NodeAttempt.State Id data.k payloadBits) (NodeAttempt.State Id data.k payloadBits) :=
  if j < last data then
    let g := guess data j
    let r := data.trials g
    let hg := initial_le_guess data j
    NodeAttempt.program a data.n r (data.horizon g) data.R g data.k payloadBits
      (NodeEncoding.tokenBits data.n exponent) (NodeEncoding.tagBits data.n exponent)
      (by have := data.n_large; omega) (data.trials_pos hg) (data.trials_le_vertices hg)
      (NodeEncoding.code ids r)
      (NodeEncoding.tokenEncoding ids data.n r exponent (by have := data.n_large; omega)
        (data.trials_pos hg) (data.trials_le_vertices hg) hid)
      (NodeEncoding.taggedEncoding ids data.n r exponent (by have := data.n_large; omega)
        (data.trials_pos hg) (data.trials_le_vertices hg) hid)
  else NodeAttempt.fallback data.k payloadBits data.R

noncomputable def program (data : RunParameters.Data) (a bfs payloadBits exponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^exponent) :
    Program Id (ControlLoop.Memory (NodeAttempt.State Id data.k payloadBits))
      (ControlLoop.Memory (NodeAttempt.State Id data.k payloadBits)) :=
  ControlLoop.loop (body data a payloadBits exponent ids hid) NodeAttempt.success
    (charge data a bfs) (last data+1)

def initial (data : RunParameters.Data) (bfs payloadBits : ℕ) (view : View Id)
    (depth : ℕ) (input : Option (Fin data.k → NodePayload.Value payloadBits)) :
    ControlLoop.Memory (NodeAttempt.State Id data.k payloadBits) view where
  core := NodeAttempt.initial data.k payloadBits view depth input
  halted := false
  elapsed := bfs*data.R
  attempts := 0

theorem body_round_bound (data : RunParameters.Data) (a bfs payloadBits exponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^exponent) (j : ℕ) :
    (body data a payloadBits exponent ids hid j).rounds ≤ charge data a bfs j := by
  unfold body
  split_ifs with hj
  · have hp := NodeAttempt.program_round_bound (Id := Id) a data.n (data.trials (guess data j))
      (data.horizon (guess data j)) data.R (guess data j) data.k payloadBits
      (NodeEncoding.tokenBits data.n exponent) (NodeEncoding.tagBits data.n exponent)
      data.n_large (data.trials_pos (initial_le_guess data j))
      (data.trials_le_vertices (initial_le_guess data j))
      (data.horizon_pos (initial_le_guess data j))
      (NodeEncoding.code ids (data.trials (guess data j)))
      (NodeEncoding.tokenEncoding ids data.n (data.trials (guess data j)) exponent
        (by have := data.n_large; omega) (data.trials_pos (initial_le_guess data j))
        (data.trials_le_vertices (initial_le_guess data j)) hid)
      (NodeEncoding.taggedEncoding ids data.n (data.trials (guess data j)) exponent
        (by have := data.n_large; omega) (data.trials_pos (initial_le_guess data j))
        (data.trials_le_vertices (initial_le_guess data j)) hid)
    apply hp.trans ((data.attempt_budget a (initial_le_guess data j)).trans ?_)
    unfold charge budget
    simpa only [one_mul] using Nat.mul_le_mul_right (guess data j)
      (Nat.mul_le_mul_right (Parameters.budget a data.n) (show 1 ≤ bfs+1 by omega))
  · rw [NodeAttempt.fallback_rounds]
    have hs := Doubling.firstAtLeast_spec data.initial data.fallback data.initial_pos
    have hm := Doubling.guess_monotone data.initial (show last data ≤ j by omega)
    have hguess : data.R+data.k ≤ guess data j := hs.trans hm
    have hb := budget_pos data a bfs
    unfold charge
    nlinarith

def bitBound (data : RunParameters.Data) (idExponent packetExponent payloadExponent : ℕ) : ℕ :=
  (118+idExponent+packetExponent+payloadExponent)*Nat.clog 2 data.n

theorem body_bit_bound (data : RunParameters.Data) (a payloadBits idExponent packetExponent payloadExponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^idExponent)
    (hpackets : data.k ≤ data.n^packetExponent)
    (hpayload : payloadBits ≤ payloadExponent*Nat.clog 2 data.n) (j : ℕ) :
    (body data a payloadBits idExponent ids hid j).maxBits ≤
      bitBound data idExponent packetExponent payloadExponent := by
  have hp := Counters.payload_message_bits hpackets hpayload
  have ht := NodeEncoding.token_bits_le data.n_large idExponent
  have htag := NodeEncoding.tag_bits_le data.n_large idExponent
  have hc := Nat.clog_pos (by decide : 1 < 2) data.n_large
  have hp' : Nat.clog 2 data.k+payloadBits ≤ bitBound data idExponent packetExponent payloadExponent := by
    unfold bitBound
    nlinarith
  unfold body
  split_ifs
  · apply NodeAttempt.program_bits a data.n (data.trials (guess data j))
      (data.horizon (guess data j)) data.R (guess data j) data.k payloadBits
      (NodeEncoding.tokenBits data.n idExponent) (NodeEncoding.tagBits data.n idExponent)
      (bitBound data idExponent packetExponent payloadExponent) data.n_large
      (data.trials_pos (initial_le_guess data j)) (data.trials_le_vertices (initial_le_guess data j))
    · unfold bitBound; nlinarith
    · unfold bitBound; nlinarith
    · unfold bitBound; nlinarith
    · unfold bitBound; nlinarith
    · exact hp'
  · exact (NodeAttempt.fallback_bits data.k payloadBits data.R).trans hp'

theorem program_bit_bound (data : RunParameters.Data) (a bfs payloadBits idExponent packetExponent payloadExponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^idExponent)
    (hpackets : data.k ≤ data.n^packetExponent)
    (hpayload : payloadBits ≤ payloadExponent*Nat.clog 2 data.n) :
    (program data a bfs payloadBits idExponent ids hid).maxBits ≤
      bitBound data idExponent packetExponent payloadExponent := by
  apply ControlLoop.loop_bits
  intro j _
  exact body_bit_bound data a payloadBits idExponent packetExponent payloadExponent ids hid hpackets hpayload j

theorem program_rounds (data : RunParameters.Data) (a bfs payloadBits exponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^exponent) :
    (program data a bfs payloadBits exponent ids hid).rounds =
      ∑ j ∈ Finset.range (last data+1), charge data a bfs j :=
  ControlLoop.loop_rounds _ _ _ _ (fun j _ => body_round_bound data a bfs payloadBits exponent ids hid j)

theorem worst_case (data : RunParameters.Data) (a bfs payloadBits exponent : ℕ)
    (ids : Id ↪ ℕ) (hid : ∀ v, ids v ≤ data.n^exponent) :
    bfs*data.R+(program data a bfs payloadBits exponent ids hid).rounds ≤
      4*budget data a bfs*(data.R+data.k) := by
  rw [program_rounds]
  exact Doubling.totalRounds_le_four_target data.initial_pos data.initial_le_fallback.le
    (initialization_bound data a bfs) (fun _ _ => le_rfl) le_rfl

end Congest.NodeProtocol
