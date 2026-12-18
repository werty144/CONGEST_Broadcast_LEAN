import Congest.Grids

/-!
Explicit finite wire alphabets for the rational grids. An integer in
`Fin (2^b)` is a b-bit wire value. No transmitted real number is assumed.
-/

namespace Congest.Encoding

def gridBits (n : ℕ) : ℕ := 27+8*Nat.clog 2 n

theorem x_alphabet_bound {n : ℕ} (hn : 0 < n) :
    Grids.xSize n+1 ≤ 2^(gridBits n) := by
  have hn2 := Nat.le_pow_clog (by omega : 1 < 2) n
  have hn8 := Nat.pow_le_pow_left hn2 8
  have hp : (2^(Nat.clog 2 n))^8 = 2^(8*Nat.clog 2 n) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hp] at hn8
  have hpos : 0 < 2^(8*Nat.clog 2 n) := by positivity
  unfold Grids.xSize gridBits
  rw [pow_add]
  norm_num
  omega

theorem y_alphabet_bound {n : ℕ} (hn : 0 < n) :
    Grids.ySize n+1 ≤ 2^(gridBits n) := by
  have hn1 : 1 ≤ n := hn
  have hp : n^3 ≤ n^8 := Nat.pow_le_pow_right hn1 (by omega)
  have hxy : Grids.ySize n ≤ Grids.xSize n := by
    unfold Grids.ySize Grids.xSize
    exact (Nat.mul_le_mul_left 524288 hp).trans
      (Nat.mul_le_mul_right (n^8) (by norm_num : 524288 ≤ 67108864))
  exact (Nat.add_le_add_right hxy 1).trans (x_alphabet_bound hn)

def xWire {n : ℕ} (hn : 0 < n) (i : Fin (Grids.xSize n+1)) : Fin (2^(gridBits n)) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (x_alphabet_bound hn)⟩

def yWire {n : ℕ} (hn : 0 < n) (i : Fin (Grids.ySize n+1)) : Fin (2^(gridBits n)) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (y_alphabet_bound hn)⟩

theorem xWire_injective {n : ℕ} (hn : 0 < n) : Function.Injective (xWire hn) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun z : Fin (2^(gridBits n)) => z.val) h

theorem yWire_injective {n : ℕ} (hn : 0 < n) : Function.Injective (yWire hn) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun z : Fin (2^(gridBits n)) => z.val) h

/-- The bit bound is explicitly affine in the binary ceiling logarithm. -/
theorem gridBits_le {n : ℕ} (hn : 2 ≤ n) : gridBits n ≤ 35*Nat.clog 2 n := by
  have h := Nat.clog_pos (by omega : 1 < 2) hn
  unfold gridBits
  omega

end Congest.Encoding
