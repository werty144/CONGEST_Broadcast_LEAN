import Congest.UniformProtocol
import Congest.Wire

/-! Actual optimizer transcript alphabet, including its optional-value flags
and a phase tag. -/

namespace Congest.ProtocolEncoding

open ComputableProtocol

def messageBits (n : ℕ) : ℕ := 3 * (Wire.xBits n + 1) + 1

theorem y_fits_x (n : ℕ) : Grids.ySize n + 1 ≤ 2^(Wire.xBits n) := by
  apply (Wire.y_alphabet n).trans
  apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
  unfold Wire.yBits Wire.xBits Wire.polynomialBits
  omega

theorem option_x (n : ℕ) :
    Fintype.card (Option (Fin (RationalGrids.xCount n + 1))) ≤ 2^(Wire.xBits n + 1) := by
  simp only [Fintype.card_option, Fintype.card_fin, pow_succ]
  have h := Wire.x_alphabet n
  have hp : 0 < 2^(Wire.xBits n) := by positivity
  omega

theorem option_y (n : ℕ) :
    Fintype.card (Option (Fin (Grids.ySize n + 1))) ≤ 2^(Wire.xBits n + 1) := by
  simp only [Fintype.card_option, Fintype.card_fin, pow_succ]
  have h := y_fits_x n
  have hp : 0 < 2^(Wire.xBits n) := by positivity
  omega

theorem triple_card {T : Type*} [Fintype T] :
    Fintype.card (Triple T) = (Fintype.card T)^3 := by
  simp only [Triple, Fintype.card_prod]
  ring

theorem triple_option_x (n : ℕ) :
    Fintype.card (Triple (Option (Fin (RationalGrids.xCount n + 1)))) ≤
      2^(3 * (Wire.xBits n + 1)) := by
  rw [triple_card]
  have h := Nat.pow_le_pow_left (option_x n) 3
  convert h using 1
  rw [← pow_mul]
  congr 1
  omega

theorem triple_option_y (n : ℕ) :
    Fintype.card (Triple (Option (Fin (Grids.ySize n + 1)))) ≤
      2^(3 * (Wire.xBits n + 1)) := by
  rw [triple_card]
  have h := Nat.pow_le_pow_left (option_y n) 3
  convert h using 1
  rw [← pow_mul]
  congr 1
  omega

/-- A computable binary encoding of a triple of bounded indices. -/
def tripleEmbedding (N b : ℕ) (h : N ≤ 2^b) : Triple (Fin N) ↪ Fin (2^(3*b)) := by
  let e : Fin N ↪ Fin (2^b) := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  let lift : Triple (Fin N) ↪ Triple (Fin (2^b)) := e.prodMap (e.prodMap e)
  let flatten : Triple (Fin (2^b)) ≃ Fin ((2^b) * ((2^b) * (2^b))) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  have heq : (2^b) * ((2^b) * (2^b)) = 2^(3*b) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  exact lift.trans (flatten.trans (finCongr heq)).toEmbedding

def primalTripleEncoding (n : ℕ) : Triple (UniformProtocol.XI n) ↪ Fin (2^(3 * Wire.xBits n)) :=
  tripleEmbedding _ _ (Wire.x_alphabet n)

def dualTripleEncoding (n : ℕ) : Triple (UniformProtocol.YI n) ↪ Fin (2^(3 * Wire.xBits n)) :=
  tripleEmbedding _ _ (y_fits_x n)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]

/-- The actual transcript Message type, not an assumed wire format, has this
finite binary alphabet. The sum tag is counted even though its phase is known. -/
theorem message_alphabet (P : NetProblem G red blue) :
    Fintype.card (Message G red blue P) ≤ 2^(messageBits P.n) := by
  change Fintype.card (Sum (Triple (Option (YIndex P))) (Triple (Option (XIndex P)))) ≤ _
  rw [Fintype.card_sum]
  calc
    _ ≤ 2^(3 * (Wire.xBits P.n + 1)) + 2^(3 * (Wire.xBits P.n + 1)) :=
      Nat.add_le_add (triple_option_y P.n) (triple_option_x P.n)
    _ = 2^(messageBits P.n) := by unfold messageBits; rw [pow_succ]; omega

theorem message_bits_le (P : NetProblem G red blue) :
    messageBits P.n ≤ 115 * Nat.clog 2 P.n := by
  have h := Wire.option_triple_bits_le P.large
  have hc := Nat.clog_pos (by decide : 1 < 2) P.large
  unfold messageBits
  omega

/-- A fixed list of d polynomially bounded control fields has a logarithmic
wire alphabet; d is independent of the graph size. -/
theorem control_record_alphabet (n d b k : ℕ) :
    Fintype.card (Fin d → Fin (2^b * n^k + 1)) ≤
      2^(d * Wire.polynomialBits n b k) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  have h := Nat.pow_le_pow_left (Wire.polynomial_alphabet n b k) d
  convert h using 1
  rw [← pow_mul]
  congr 1
  exact Nat.mul_comm _ _

end Congest.ProtocolEncoding
