import Congest.FiniteEvaluation

/-! Executable rational grids used by the finite precision optimizer. -/

namespace Congest.RationalGrids

open Real FiniteEvaluation LocalSteps

def nu (n : ℕ) : ℚ := 1 / (64 * (n : ℚ) ^ 4)
def rho (n : ℕ) : ℚ := 1 / (262144 * (n : ℚ) ^ 3)
def xCount (n : ℕ) : ℕ := 4 * Grids.xSize n

@[simp] theorem cast_nu (n : ℕ) : (nu n : ℝ) = Grids.nu n := by
  unfold nu Grids.nu
  push_cast
  rfl

@[simp] theorem cast_rho (n : ℕ) : (rho n : ℝ) = Grids.rho n := by
  unfold rho Grids.rho
  push_cast
  rfl

theorem nu_pos {n : ℕ} (hn : 0 < n) : 0 < nu n := by unfold nu; positivity
theorem rho_pos {n : ℕ} (hn : 0 < n) : 0 < rho n := by unfold rho; positivity
theorem xCount_pos {n : ℕ} (hn : 0 < n) : 0 < xCount n := by
  unfold xCount
  exact Nat.mul_pos (by decide) (Grids.xSize_pos hn)

theorem floor_le_small {n : ℕ} (hn : 0 < n) : Grids.nu n ≤ 1 / 64 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hnR
  unfold Grids.nu
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64)
  nlinarith

theorem rho_le_small {n : ℕ} (hn : 0 < n) : Grids.rho n ≤ 1 / 262144 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
  unfold Grids.rho
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 262144)
  nlinarith

/-- Four times the previous grid resolution accommodates rational logarithm
approximation and finite nearest-grid selection. -/
def grid (n : ℕ) (hn : 0 < n) (U : ℚ) (hUlo : 1 ≤ U) (hUhi : U ≤ 4 * n) : LogGrid where
  a := nu n
  b := U
  ρ := rho n
  N := xCount n
  positive := nu_pos hn
  increasing := by
    have hnu := floor_le_small hn
    have hU : (1 : ℝ) ≤ U := by exact_mod_cast hUlo
    have h : (nu n : ℝ) < U := by rw [cast_nu]; linarith
    exact_mod_cast h
  precision := rho_pos hn
  nonempty := xCount_pos hn
  mesh := by
    have hU : (U : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hUhi
    have hm := Grids.x_mesh hn hU
    simp only [cast_nu, cast_rho]
    unfold xCount
    push_cast
    calc
      ((U : ℝ) - Grids.nu n) / (4 * (Grids.xSize n : ℝ)) =
          (((U : ℝ) - Grids.nu n) / (Grids.xSize n : ℝ)) / 4 := by ring
      _ ≤ (Grids.nu n * Grids.rho n) / 4 := div_le_div_of_nonneg_right hm (by norm_num)
      _ = Grids.nu n * (Grids.rho n / 4) := by ring
  width := by
    simp only [cast_nu, cast_rho]
    have hν := Grids.nu_pos hn
    have hlog := Regularizer.log_sub_lower (by norm_num : (0 : ℝ) < 1) hν
    simp only [Real.log_one, zero_sub, div_one] at hlog
    have hU : (1 : ℝ) ≤ U := by exact_mod_cast hUlo
    have hlogU := Real.log_nonneg hU
    have hnu := floor_le_small hn
    have hrho := rho_le_small hn
    linarith

def index (a b : ℚ) (N : ℕ) (z : ℚ) : ℕ := ⌊(N : ℚ) * (z - a) / (b - a)⌋₊
def decode (a b : ℚ) (N i : ℕ) : ℚ := a + (b - a) * (i : ℚ) / (N : ℚ)
def round (a b : ℚ) (N : ℕ) (z : ℚ) : ℚ := decode a b N (index a b N z)
def clip (a b z : ℚ) : ℚ := min b (max a z)

@[simp, norm_cast] theorem natFloor_cast (q : ℚ) : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

@[simp] theorem cast_clip (a b z : ℚ) :
    (clip a b z : ℝ) = LocalSteps.clip (a : ℝ) (b : ℝ) (z : ℝ) := by
  simp only [clip, LocalSteps.clip, Rat.cast_min, Rat.cast_max]

@[simp] theorem cast_decode (a b : ℚ) (N i : ℕ) :
    (decode a b N i : ℝ) = Grids.decode (a : ℝ) (b : ℝ) N i :=
  (Grids.decode_rational a b N i).symm

theorem index_cast (a b z : ℚ) (N : ℕ) :
    index a b N z = Grids.index (a : ℝ) (b : ℝ) N (z : ℝ) := by
  unfold index Grids.index
  have h : (((N : ℚ) * (z - a) / (b - a) : ℚ) : ℝ) =
      (N : ℝ) * ((z : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by push_cast; rfl
  rw [← h, natFloor_cast]

@[simp] theorem cast_round (a b z : ℚ) (N : ℕ) :
    (round a b N z : ℝ) = Grids.round (a : ℝ) (b : ℝ) N (z : ℝ) := by
  unfold round Grids.round
  rw [cast_decode, index_cast]

def dualIndex (n : ℕ) (z : ℚ) : ℕ := index (-1) 1 (Grids.ySize n) (clip (-1) 1 z)
def dualRound (n : ℕ) (z : ℚ) : ℚ := decode (-1) 1 (Grids.ySize n) (dualIndex n z)

theorem dualRound_cast (n : ℕ) (z : ℚ) :
    (dualRound n z : ℝ) = Grids.round (-1) 1 (Grids.ySize n) (LocalSteps.clip (-1) 1 (z : ℝ)) := by
  change (round (-1) 1 (Grids.ySize n) (clip (-1) 1 z) : ℝ) = _
  rw [cast_round, cast_clip]
  norm_num

theorem dualRound_mem {n : ℕ} (hn : 0 < n) (z : ℚ) : |dualRound n z| ≤ 1 := by
  have hc := LocalSteps.clip_mem (z := (z : ℝ)) (by norm_num : (-1 : ℝ) ≤ 1)
  have h := Grids.round_mem (by norm_num : (-1 : ℝ) < 1) (Grids.ySize_pos hn) hc
  have h' : |(dualRound n z : ℝ)| ≤ 1 := by
    rw [dualRound_cast]
    exact abs_le.mpr ⟨h.1, h.2.trans hc.2⟩
  exact_mod_cast h'

theorem dualRound_error {n : ℕ} (hn : 0 < n) (z : ℚ) :
    |(dualRound n z : ℝ) - LocalSteps.clip (-1) 1 (z : ℝ)| ≤ Grids.rho n := by
  rw [dualRound_cast]
  have h := Grids.round_error (by norm_num : (-1 : ℝ) < 1) (Grids.ySize_pos hn)
    (LocalSteps.clip_mem (z := (z : ℝ)) (by norm_num : (-1 : ℝ) ≤ 1))
  rwa [Grids.y_mesh hn] at h

theorem dualRound_left {n : ℕ} (z : ℚ)
    (h : LocalSteps.clip (-1) 1 (z : ℝ) = -1) : (dualRound n z : ℝ) = -1 := by
  rw [dualRound_cast, h, Grids.round_left]

theorem dualRound_right {n : ℕ} (hn : 0 < n) (z : ℚ)
    (h : LocalSteps.clip (-1) 1 (z : ℝ) = 1) : (dualRound n z : ℝ) = 1 := by
  rw [dualRound_cast, h, Grids.round_right (by norm_num : (-1 : ℝ) < 1) (Grids.ySize_pos hn)]

theorem dualIndex_le (n : ℕ) (z : ℚ) : dualIndex n z ≤ Grids.ySize n := by
  unfold dualIndex
  rw [index_cast, cast_clip]
  norm_num only [Rat.cast_neg, Rat.cast_one]
  exact Grids.index_le (by norm_num : (-1 : ℝ) < 1)
    (LocalSteps.clip_mem (z := (z : ℝ)) (by norm_num : (-1 : ℝ) ≤ 1))

end Congest.RationalGrids
