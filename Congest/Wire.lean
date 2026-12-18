import Congest.Encoding
import Congest.RationalGrids

/-!
Explicit binary alphabet bounds for the executable rational-grid variant.
These bounds concern transmitted indices; decoded rational numerators and
denominators may be much larger because local memory is unrestricted.
-/

namespace Congest.Wire

def polynomialBits (n b d : ℕ) : ℕ := b+1+d*Nat.clog 2 n

theorem polynomial_alphabet (n b d : ℕ) :
    2^b*n^d+1 ≤ 2^(polynomialBits n b d) := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) n
  have hd := Nat.pow_le_pow_left hn d
  have hp : (2^(Nat.clog 2 n))^d = 2^(d*Nat.clog 2 n) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hp] at hd
  have hm := Nat.mul_le_mul_left (2^b) hd
  have hpos : 0 < 2^(b+d*Nat.clog 2 n) := by positivity
  rw [← pow_add] at hm
  have he : polynomialBits n b d = (b+d*Nat.clog 2 n)+1 := by unfold polynomialBits; omega
  rw [he,pow_succ]
  omega

theorem polynomial_bits_le {n b d : ℕ} (hn : 2 ≤ n) :
    polynomialBits n b d ≤ (b+d+1)*Nat.clog 2 n := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  unfold polynomialBits
  nlinarith

def xBits (n : ℕ) : ℕ := polynomialBits n 28 8
def yBits (n : ℕ) : ℕ := polynomialBits n 19 3
def outputBits (n : ℕ) : ℕ := polynomialBits n 12 5

theorem x_alphabet (n : ℕ) : RationalGrids.xCount n+1 ≤ 2^(xBits n) := by
  simpa [xBits,RationalGrids.xCount,Grids.xSize,← Nat.mul_assoc] using polynomial_alphabet n 28 8

theorem y_alphabet (n : ℕ) : Grids.ySize n+1 ≤ 2^(yBits n) := by
  simpa [yBits,Grids.ySize] using polynomial_alphabet n 19 3

theorem output_alphabet (n : ℕ) : 4096*n^5+1 ≤ 2^(outputBits n) := by
  simpa [outputBits] using polynomial_alphabet n 12 5

def encodeX (n : ℕ) (i : Fin (RationalGrids.xCount n+1)) : Fin (2^(xBits n)) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (x_alphabet n)⟩

def encodeY (n : ℕ) (i : Fin (Grids.ySize n+1)) : Fin (2^(yBits n)) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (y_alphabet n)⟩

@[simp] theorem encodeX_val (n : ℕ) (i : Fin (RationalGrids.xCount n+1)) :
    (encodeX n i).val = i.val := rfl

@[simp] theorem encodeY_val (n : ℕ) (i : Fin (Grids.ySize n+1)) :
    (encodeY n i).val = i.val := rfl

theorem x_bits_le {n : ℕ} (hn : 2 ≤ n) : xBits n ≤ 37*Nat.clog 2 n :=
  polynomial_bits_le hn

theorem y_bits_le {n : ℕ} (hn : 2 ≤ n) : yBits n ≤ 23*Nat.clog 2 n :=
  polynomial_bits_le hn

theorem output_bits_le {n : ℕ} (hn : 2 ≤ n) : outputBits n ≤ 18*Nat.clog 2 n :=
  polynomial_bits_le hn

/-- A constant-size triple of coordinate indices has a logarithmic alphabet. -/
theorem triple_alphabet (n : ℕ) :
    Fintype.card (Fin (2^(xBits n)) × Fin (2^(xBits n)) × Fin (2^(xBits n))) =
      2^(3*xBits n) := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  rw [← pow_add,← pow_add]
  congr 1
  omega

theorem triple_bits_le {n : ℕ} (hn : 2 ≤ n) : 3*xBits n ≤ 111*Nat.clog 2 n := by
  have h := x_bits_le hn
  omega

theorem option_alphabet (b : ℕ) : Fintype.card (Option (Fin (2^b))) ≤ 2^(b+1) := by
  simp only [Fintype.card_option,Fintype.card_fin,pow_succ]
  have hp : 0 < 2^b := by positivity
  omega

theorem option_triple_alphabet (n : ℕ) :
    Fintype.card (Option (Fin (2^(xBits n))) × Option (Fin (2^(xBits n))) ×
      Option (Fin (2^(xBits n)))) ≤ 2^(3*(xBits n+1)) := by
  have h := Nat.pow_le_pow_left (option_alphabet (xBits n)) 3
  simp only [Fintype.card_prod]
  convert h using 1
  · ring
  · rw [← pow_mul]
    congr 1
    omega

theorem option_triple_bits_le {n : ℕ} (hn : 2 ≤ n) :
    3*(xBits n+1) ≤ 114*Nat.clog 2 n := by
  have h := x_bits_le hn
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  omega

end Congest.Wire
