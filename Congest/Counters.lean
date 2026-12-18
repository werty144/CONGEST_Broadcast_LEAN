import Congest.Runtime
import Congest.Wire

/-!
Polynomial bounds on the actual execution counters. The polynomial packet
bound is needed for encoding, not for the optimization or probability proofs.
The constants may depend on the requested failure exponent and on the fixed
BFS implementation, but not on the graph or packet instance.
-/

namespace Congest.Counters

theorem logSize_le (n : ℕ) : Parameters.logSize n ≤ n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2^n := by positivity
      omega

theorem coefficient_alphabet (n C d : ℕ) :
    C*n^d+1 ≤ 2^(Wire.polynomialBits n (Nat.clog 2 C) d) := by
  have hC := Nat.le_pow_clog (by decide : 1 < 2) C
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (n^d) hC) 1).trans
    (Wire.polynomial_alphabet n (Nat.clog 2 C) d)

theorem coefficient_bits {n : ℕ} (hn : 2 ≤ n) (C d : ℕ) :
    Wire.polynomialBits n (Nat.clog 2 C) d ≤
      (Nat.clog 2 C+d+1)*Nat.clog 2 n := by
  exact Wire.polynomial_bits_le hn

/-- A directly executable encoding, preserving the integer field exactly. -/
def coefficientEncoding (n C d : ℕ) :
    Fin (C*n^d+1) ↪ Fin (2^(Wire.polynomialBits n (Nat.clog 2 C) d)) :=
  ⟨Fin.castLE (coefficient_alphabet n C d),
    Fin.castLE_injective (coefficient_alphabet n C d)⟩

theorem packets_and_vertices {n k b : ℕ} (hn : 1 ≤ n) (hk : k ≤ n^b) :
    n ≤ n^(max b 1) ∧ k ≤ n^(max b 1) := by
  constructor
  · have h := Nat.pow_le_pow_right hn (le_max_right b 1)
    simpa only [pow_one] using h
  · exact hk.trans (Nat.pow_le_pow_right hn (le_max_left b 1))

theorem packet_index_bits {n k b : ℕ} (hk : k ≤ n^b) : Nat.clog 2 k ≤ b*Nat.clog 2 n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    k ≤ n^b := hk
    _ ≤ (2^(Nat.clog 2 n))^b := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) b
    _ = 2^(b*Nat.clog 2 n) := by rw [← pow_mul,Nat.mul_comm]

theorem payload_message_bits {n k b payloadBits p : ℕ} (hk : k ≤ n^b)
    (hp : payloadBits ≤ p*Nat.clog 2 n) :
    Nat.clog 2 k+payloadBits ≤ (b+p)*Nat.clog 2 n := by
  have h := packet_index_bits hk
  rw [Nat.add_mul]
  omega

namespace Data

variable (d : RunParameters.Data) {b : ℕ} (hk : d.k ≤ d.n^b)

include hk in
theorem fallback_le : d.fallback ≤ 2*d.n^(max b 1) := by
  obtain ⟨hn,hk'⟩ := packets_and_vertices (by have := d.n_large; omega) hk
  have hR := d.radius_bound.trans (Nat.sub_le d.n 1)
  unfold RunParameters.Data.fallback
  omega

theorem budget_le (a : ℕ) :
    Parameters.budget a d.n ≤ 4294967296*(a+2)*d.n^3 := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (logSize_le d.n) 3)

theorem phases_le (a : ℕ) : Parameters.phases a d.n ≤ 32*(a+2)*d.n :=
  Nat.mul_le_mul_left _ (logSize_le d.n)

theorem cap_le : Parameters.cap d.n ≤ 128*d.n :=
  (Parameters.cap_le d.n_large).trans (Nat.mul_le_mul_left _ (logSize_le d.n))

end Data

namespace Context

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (C : Runtime.Context V) {b : ℕ} (hk : C.data.k ≤ C.data.n^b)

include hk in
theorem guess_le {j : ℕ} (hj : j ≤ C.last) : C.guess j ≤ 4*C.data.n^(max b 1) := by
  have hmono := Doubling.guess_monotone C.data.initial hj
  have hlast := Doubling.firstAtLeast_lt_twice C.data.initial_pos C.data.initial_le_fallback.le
  have hf := Data.fallback_le C.data hk
  change Doubling.guess C.data.initial j ≤ _
  change Doubling.guess C.data.initial j ≤
    Doubling.guess C.data.initial (Doubling.firstAtLeast C.data.initial C.data.fallback
      C.data.initial_pos) at hmono
  omega

include hk in
theorem index_le {j : ℕ} (hj : j ≤ C.last) : j+1 ≤ 4*C.data.n^(max b 1) :=
  (Doubling.index_le_guess C.data.initial_pos j).trans (guess_le C hk hj)

include hk in
/-- A bound on every physical round counter, including unsuccessful attempts. -/
theorem rounds_le (a bfs : ℕ) (ω : C.Outcome a) :
    C.rounds a bfs ω ≤
      34359738368*(bfs+1)*(a+2)*C.data.n^(max b 1+3) := by
  have hw := C.worst_case a bfs ω
  have hb := Data.budget_le C.data a
  have hf := Data.fallback_le C.data hk
  calc
    C.rounds a bfs ω ≤ 4*C.budget a bfs*C.data.fallback := hw
    _ ≤ 4*((bfs+1)*(4294967296*(a+2)*C.data.n^3))*(2*C.data.n^(max b 1)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (bfs+1) hb)) hf
    _ = _ := by rw [pow_add]; ring

theorem token_count_le (j : ℕ) :
    C.data.n*C.data.trials (C.guess j) ≤ C.data.n^2 := by
  have h := Nat.mul_le_mul_left C.data.n
    (C.data.trials_le_vertices (C.initial_le_guess j))
  simpa only [pow_two] using h

/-- A token's actual wire ID uses its supplied origin identifier and trial
number, so it is polynomial when the original identifiers are polynomial. -/
theorem token_id_le {id exponent trial j : ℕ}
    (hid : id ≤ C.data.n^exponent) (htrial : trial < C.data.trials (C.guess j)) :
    C.data.trials (C.guess j)*id+trial ≤ 2*C.data.n^(exponent+1) := by
  have hr := C.data.trials_le_vertices (C.initial_le_guess j)
  have hn : 1 ≤ C.data.n := by have := C.data.n_large; omega
  have hpower : 1 ≤ C.data.n^exponent := Nat.one_le_pow _ _ hn
  have hm := Nat.mul_le_mul hr hid
  have hbase : C.data.n ≤ C.data.n*C.data.n^exponent := by nlinarith
  rw [pow_succ]
  nlinarith

end Context
end Congest.Counters
