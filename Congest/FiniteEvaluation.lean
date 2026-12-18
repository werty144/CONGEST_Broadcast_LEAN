import Congest.LogApprox
import Congest.Grids

/-!
# Finite rational selection of an approximate exponential response

The executable selector tests only rational inequalities. Its analysis compares
with an exact clipped logarithm and proves endpoint preservation and the
required logarithmic error. Exact real exponentials appear only in the proof,
never in the executable selection rule.
-/

namespace Congest.FiniteEvaluation

open Finset Real
open Congest.LocalSteps

/-- A finite rational search for the closest approximate grid logarithm. -/
def nearest (N : ℕ) (ell : ℚ) (p : Fin (N + 1) → ℚ) : Fin (N + 1) :=
  ((List.finRange (N + 1)).argmin (fun i => |p i - ell|)).getD 0

theorem nearest_min (N : ℕ) (ell : ℚ) (p : Fin (N + 1) → ℚ) (i : Fin (N + 1)) :
    |p (nearest N ell p) - ell| ≤ |p i - ell| := by
  unfold nearest
  cases h : (List.finRange (N + 1)).argmin (fun i => |p i - ell|) with
  | none =>
    have hc := List.argmin_eq_none.mp h
    have hn := List.finRange_eq_nil.mp hc
    omega
  | some k =>
    simp only [Option.getD_some]
    exact List.le_of_mem_argmin (f := fun i => |p i - ell|)
      (List.mem_finRange i) (by simp [h])

/-- The endpoint thresholds leave slack for the log approximation errors. -/
def pickIndex (N : ℕ) (ell lo hi ρ : ℚ) (p : Fin (N + 1) → ℚ) : Fin (N + 1) :=
  if ell ≤ lo + ρ / 2 then 0
  else if hi - ρ / 2 ≤ ell then Fin.last N
  else nearest N ell p

/-- A clipped lower endpoint is preserved using rational tests alone. -/
theorem pickIndex_left
    (N : ℕ) (ell lo hi ρ : ℚ) (p : Fin (N + 1) → ℚ) (a l : ℝ)
    (hρ : 0 < ρ)
    (hell : |(ell : ℝ) - l| ≤ (ρ : ℝ) / 8)
    (hlo : |(lo : ℝ) - a| ≤ (ρ : ℝ) / 8)
    (hl : l ≤ a) : pickIndex N ell lo hi ρ p = 0 := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have htestR : (ell : ℝ) ≤ (lo : ℝ) + (ρ : ℝ) / 2 := by
    have he := abs_le.mp hell
    have ha := abs_le.mp hlo
    linarith
  have htest : ell ≤ lo + ρ / 2 := by exact_mod_cast htestR
  simp [pickIndex, htest]

/-- A clipped upper endpoint is preserved, including the order of tests. -/
theorem pickIndex_right
    (N : ℕ) (ell lo hi ρ : ℚ) (p : Fin (N + 1) → ℚ) (a b l : ℝ)
    (hρ : 0 < ρ) (hwidth : (ρ : ℝ) ≤ b - a)
    (hell : |(ell : ℝ) - l| ≤ (ρ : ℝ) / 8)
    (hlo : |(lo : ℝ) - a| ≤ (ρ : ℝ) / 8)
    (hhi : |(hi : ℝ) - b| ≤ (ρ : ℝ) / 8)
    (hl : b ≤ l) : pickIndex N ell lo hi ρ p = Fin.last N := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have he := abs_le.mp hell
  have ha := abs_le.mp hlo
  have hb := abs_le.mp hhi
  have hnotR : ¬ (ell : ℝ) ≤ (lo : ℝ) + (ρ : ℝ) / 2 := by linarith
  have htestR : (hi : ℝ) - (ρ : ℝ) / 2 ≤ (ell : ℝ) := by linarith
  have hnot : ¬ ell ≤ lo + ρ / 2 := by exact_mod_cast hnotR
  have htest : hi - ρ / 2 ≤ ell := by exact_mod_cast htestR
  simp [pickIndex, hnot, htest]

/-- Accuracy of the rational selector. The mesh assumption supplies one grid
logarithm within rho/4 of an interior exponent; the selector itself finds the
nearest approximate logarithm by a finite rational search. -/
theorem pickIndex_error
    (N : ℕ) (ell lo hi ρ : ℚ) (p : Fin (N + 1) → ℚ)
    (L : Fin (N + 1) → ℝ) (a b l : ℝ)
    (hρ : 0 < ρ) (hab : a ≤ b)
    (hleft : L 0 = a) (hright : L (Fin.last N) = b)
    (hell : |(ell : ℝ) - l| ≤ (ρ : ℝ) / 8)
    (hlo : |(lo : ℝ) - a| ≤ (ρ : ℝ) / 8)
    (hhi : |(hi : ℝ) - b| ≤ (ρ : ℝ) / 8)
    (hp : ∀ i, |(p i : ℝ) - L i| ≤ (ρ : ℝ) / 16)
    (hcover : a ≤ l ∧ l ≤ b → ∃ i, |L i - l| ≤ (ρ : ℝ) / 4) :
    |L (pickIndex N ell lo hi ρ p) - clip a b l| ≤ (ρ : ℝ) := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have he := abs_le.mp hell
  have ha := abs_le.mp hlo
  have hb := abs_le.mp hhi
  have hclip := clip_mem (z := l) hab
  by_cases hlow : ell ≤ lo + ρ / 2
  · have hlowR : (ell : ℝ) ≤ (lo : ℝ) + (ρ : ℝ) / 2 := by exact_mod_cast hlow
    have hl : l ≤ a + (ρ : ℝ) := by linarith
    have hup : clip a b l ≤ a + (ρ : ℝ) := by
      exact (min_le_right b (max a l)).trans (max_le (by linarith) hl)
    simp only [pickIndex, if_pos hlow, hleft]
    rw [abs_of_nonpos (sub_nonpos.mpr hclip.1)]
    linarith
  · by_cases hhigh : hi - ρ / 2 ≤ ell
    · have hhighR : (hi : ℝ) - (ρ : ℝ) / 2 ≤ (ell : ℝ) := by exact_mod_cast hhigh
      have hl : b - (ρ : ℝ) ≤ l := by linarith
      have hlo' : b - (ρ : ℝ) ≤ clip a b l := by
        exact le_min (by linarith) (hl.trans (le_max_right a l))
      simp only [pickIndex, if_neg hlow, if_pos hhigh, hright]
      rw [abs_of_nonneg (sub_nonneg.mpr hclip.2)]
      linarith
    · have hlowR : ¬ (ell : ℝ) ≤ (lo : ℝ) + (ρ : ℝ) / 2 := by exact_mod_cast hlow
      have hhighR : ¬ (hi : ℝ) - (ρ : ℝ) / 2 ≤ (ell : ℝ) := by exact_mod_cast hhigh
      have hinside : a ≤ l ∧ l ≤ b := by constructor <;> linarith
      obtain ⟨i, hi⟩ := hcover hinside
      have hnearestQ := nearest_min N ell p i
      have hnearest : |(p (nearest N ell p) : ℝ) - (ell : ℝ)| ≤ |(p i : ℝ) - (ell : ℝ)| := by
        exact_mod_cast hnearestQ
      have htri1 := abs_sub_le (p i : ℝ) (L i) (ell : ℝ)
      have htri2 := abs_sub_le (L i) l (ell : ℝ)
      have hell' : |l - (ell : ℝ)| ≤ (ρ : ℝ) / 8 := by rwa [abs_sub_comm]
      have hcandidate : |(p i : ℝ) - (ell : ℝ)| ≤ 7 * (ρ : ℝ) / 16 := by
        linarith [hp i]
      have htri3 := abs_sub_le (L (nearest N ell p)) (p (nearest N ell p) : ℝ) l
      have htri4 := abs_sub_le (p (nearest N ell p) : ℝ) (ell : ℝ) l
      have hp' : |L (nearest N ell p) - (p (nearest N ell p) : ℝ)| ≤ (ρ : ℝ) / 16 := by
        rw [abs_sub_comm]
        exact hp _
      simp only [pickIndex, if_neg hlow, if_neg hhigh, clip_eq hinside.1 hinside.2]
      linarith

/-- A rational mesh with enough resolution in logarithmic coordinates. All
proof fields are erased during evaluation. -/
structure LogGrid where
  a : ℚ
  b : ℚ
  ρ : ℚ
  N : ℕ
  positive : 0 < a
  increasing : a < b
  precision : 0 < ρ
  nonempty : 0 < N
  mesh : ((b : ℝ) - (a : ℝ)) / (N : ℝ) ≤ (a : ℝ) * ((ρ : ℝ) / 4)
  width : (ρ : ℝ) ≤ log (b : ℝ) - log (a : ℝ)

namespace LogGrid

def decode (G : LogGrid) (i : Fin (G.N + 1)) : ℚ :=
  G.a + (G.b - G.a) * (i.val : ℚ) / (G.N : ℚ)

theorem decode_mem (G : LogGrid) (i : Fin (G.N + 1)) :
    G.a ≤ G.decode i ∧ G.decode i ≤ G.b := by
  have hN : (0 : ℚ) < G.N := by exact_mod_cast G.nonempty
  have hi : (i.val : ℚ) ≤ (G.N : ℚ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hw : 0 ≤ G.b - G.a := sub_nonneg.mpr G.increasing.le
  have hnonneg : 0 ≤ (G.b - G.a) * (i.val : ℚ) / (G.N : ℚ) := by positivity
  have hupper : (G.b - G.a) * (i.val : ℚ) / (G.N : ℚ) ≤ G.b - G.a := by
    apply (div_le_iff₀ hN).2
    exact mul_le_mul_of_nonneg_left hi hw
  unfold decode
  constructor <;> linarith

theorem decode_pos (G : LogGrid) (i : Fin (G.N + 1)) : 0 < G.decode i :=
  G.positive.trans_le (G.decode_mem i).1

@[simp] theorem decode_first (G : LogGrid) : G.decode 0 = G.a := by simp [decode]

@[simp] theorem decode_last (G : LogGrid) : G.decode (Fin.last G.N) = G.b := by
  have hN : (G.N : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt G.nonempty
  simp only [decode, Fin.val_last]
  field_simp
  <;> ring

theorem cast_decode (G : LogGrid) (i : Fin (G.N + 1)) :
    (G.decode i : ℝ) = Grids.decode (G.a : ℝ) (G.b : ℝ) G.N i.val := by
  exact (Grids.decode_rational G.a G.b G.N i.val).symm

def logs (G : LogGrid) (i : Fin (G.N + 1)) : ℚ :=
  LogApprox.approxLog (G.decode i) (G.ρ / 16) (G.decode_pos i) (by have := G.precision; positivity)

theorem logs_error (G : LogGrid) (i : Fin (G.N + 1)) :
    |(G.logs i : ℝ) - log (G.decode i : ℝ)| ≤ (G.ρ : ℝ) / 16 := by
  simpa only [logs, Rat.cast_div, Rat.cast_ofNat] using
    LogApprox.approxLog_correct (G.decode i) (G.ρ / 16) (G.decode_pos i)
      (by have := G.precision; positivity)

def exponent (G : LogGrid) (base offset : ℚ) (hbase : 0 < base) : ℚ :=
  LogApprox.approxLog base (G.ρ / 8) hbase (by have := G.precision; positivity) + offset

theorem exponent_error (G : LogGrid) (base offset : ℚ) (hbase : 0 < base) :
    |(G.exponent base offset hbase : ℝ) - (log (base : ℝ) + (offset : ℝ))| ≤
      (G.ρ : ℝ) / 8 := by
  have h := LogApprox.approxLog_correct base (G.ρ / 8) hbase
    (by have := G.precision; positivity)
  simpa only [exponent, Rat.cast_add, add_sub_add_right_eq_sub, Rat.cast_div, Rat.cast_ofNat] using h

/-- The transmitted primal index, obtained using only terminating rational
arithmetic and a finite search. -/
def responseIndex (G : LogGrid) (base offset : ℚ) (hbase : 0 < base) : Fin (G.N + 1) :=
  pickIndex G.N (G.exponent base offset hbase) (G.logs 0) (G.logs (Fin.last G.N)) G.ρ G.logs

def response (G : LogGrid) (base offset : ℚ) (hbase : 0 < base) : ℚ :=
  G.decode (G.responseIndex base offset hbase)

theorem response_mem (G : LogGrid) (base offset : ℚ) (hbase : 0 < base) :
    G.a ≤ G.response base offset hbase ∧ G.response base offset hbase ≤ G.b :=
  G.decode_mem _

theorem log_coverage (G : LogGrid) (l : ℝ)
    (hl : log (G.a : ℝ) ≤ l ∧ l ≤ log (G.b : ℝ)) :
    ∃ i : Fin (G.N + 1), |log (G.decode i : ℝ) - l| ≤ (G.ρ : ℝ) / 4 := by
  have ha : (0 : ℝ) < G.a := by exact_mod_cast G.positive
  have hab : (G.a : ℝ) < G.b := by exact_mod_cast G.increasing
  have hb : (0 : ℝ) < G.b := ha.trans hab
  have hx : (G.a : ℝ) ≤ exp l ∧ exp l ≤ (G.b : ℝ) := by
    constructor
    · simpa only [exp_log ha] using Real.exp_le_exp.mpr hl.1
    · simpa only [exp_log hb] using Real.exp_le_exp.mpr hl.2
  let k := Grids.index (G.a : ℝ) (G.b : ℝ) G.N (exp l)
  have hk : k < G.N + 1 := Nat.lt_succ_of_le (Grids.index_le hab hx)
  refine ⟨⟨k, hk⟩, ?_⟩
  have h := Grids.log_round_error ha hab G.nonempty hx G.mesh
  rw [Real.log_exp] at h
  simpa only [cast_decode, Grids.round, k] using h

theorem response_error (G : LogGrid) (base offset : ℚ) (hbase : 0 < base) :
    |log (G.response base offset hbase : ℝ) -
      clip (log (G.a : ℝ)) (log (G.b : ℝ)) (log (base : ℝ) + (offset : ℝ))| ≤
        (G.ρ : ℝ) := by
  have ha : (0 : ℝ) < G.a := by exact_mod_cast G.positive
  have hab : (G.a : ℝ) ≤ G.b := by exact_mod_cast G.increasing.le
  have hρ : (0 : ℝ) < G.ρ := by exact_mod_cast G.precision
  apply pickIndex_error G.N (G.exponent base offset hbase)
    (G.logs 0) (G.logs (Fin.last G.N)) G.ρ G.logs
    (fun i => log (G.decode i : ℝ)) (log (G.a : ℝ)) (log (G.b : ℝ))
    (log (base : ℝ) + (offset : ℝ)) G.precision (Real.log_le_log ha hab)
  · simp
  · simp
  · exact G.exponent_error base offset hbase
  · have h := G.logs_error 0
    simp only [decode_first] at h
    linarith
  · have h := G.logs_error (Fin.last G.N)
    simp only [decode_last] at h
    linarith
  · exact G.logs_error
  · exact G.log_coverage _

theorem response_left (G : LogGrid) (base offset : ℚ) (hbase : 0 < base)
    (hl : log (base : ℝ) + (offset : ℝ) ≤ log (G.a : ℝ)) :
    G.response base offset hbase = G.a := by
  have hρ : (0 : ℝ) < G.ρ := by exact_mod_cast G.precision
  have hlo : |(G.logs 0 : ℝ) - log (G.a : ℝ)| ≤ (G.ρ : ℝ) / 8 := by
    have h := G.logs_error 0
    simp only [decode_first] at h
    linarith
  have hindex := pickIndex_left G.N (G.exponent base offset hbase)
    (G.logs 0) (G.logs (Fin.last G.N)) G.ρ G.logs (log (G.a : ℝ))
    (log (base : ℝ) + (offset : ℝ)) G.precision
    (G.exponent_error base offset hbase) hlo hl
  unfold response responseIndex
  rw [hindex, decode_first]

theorem response_right (G : LogGrid) (base offset : ℚ) (hbase : 0 < base)
    (hl : log (G.b : ℝ) ≤ log (base : ℝ) + (offset : ℝ)) :
    G.response base offset hbase = G.b := by
  have hρ : (0 : ℝ) < G.ρ := by exact_mod_cast G.precision
  have hlo : |(G.logs 0 : ℝ) - log (G.a : ℝ)| ≤ (G.ρ : ℝ) / 8 := by
    have h := G.logs_error 0
    simp only [decode_first] at h
    linarith
  have hhi : |(G.logs (Fin.last G.N) : ℝ) - log (G.b : ℝ)| ≤ (G.ρ : ℝ) / 8 := by
    have h := G.logs_error (Fin.last G.N)
    simp only [decode_last] at h
    linarith
  have hindex := pickIndex_right G.N (G.exponent base offset hbase)
    (G.logs 0) (G.logs (Fin.last G.N)) G.ρ G.logs (log (G.a : ℝ)) (log (G.b : ℝ))
    (log (base : ℝ) + (offset : ℝ)) G.precision G.width
    (G.exponent_error base offset hbase) hlo hhi hl
  unfold response responseIndex
  rw [hindex, decode_last]

theorem response_left_of_exp (G : LogGrid) (base offset : ℚ) (hbase : 0 < base)
    (h : exp (clip (log (G.a : ℝ)) (log (G.b : ℝ))
      (log (base : ℝ) + (offset : ℝ))) = (G.a : ℝ)) :
    G.response base offset hbase = G.a := by
  apply G.response_left base offset hbase
  have ha : (0 : ℝ) < G.a := by exact_mod_cast G.positive
  have hab : (G.a : ℝ) < G.b := by exact_mod_cast G.increasing
  have hlogs : log (G.a : ℝ) < log (G.b : ℝ) := Real.log_lt_log ha hab
  have heq := congrArg Real.log h
  rw [Real.log_exp] at heq
  apply le_of_not_gt
  intro hgt
  have hc : log (G.a : ℝ) < clip (log (G.a : ℝ)) (log (G.b : ℝ))
      (log (base : ℝ) + (offset : ℝ)) :=
    lt_min hlogs (lt_max_of_lt_right hgt)
  exact (ne_of_gt hc) heq

theorem response_right_of_exp (G : LogGrid) (base offset : ℚ) (hbase : 0 < base)
    (h : exp (clip (log (G.a : ℝ)) (log (G.b : ℝ))
      (log (base : ℝ) + (offset : ℝ))) = (G.b : ℝ)) :
    G.response base offset hbase = G.b := by
  apply G.response_right base offset hbase
  have ha : (0 : ℝ) < G.a := by exact_mod_cast G.positive
  have hab : (G.a : ℝ) < G.b := by exact_mod_cast G.increasing
  have hlogs : log (G.a : ℝ) < log (G.b : ℝ) := Real.log_lt_log ha hab
  have heq := congrArg Real.log h
  rw [Real.log_exp] at heq
  apply le_of_not_gt
  intro hgt
  have hc : clip (log (G.a : ℝ)) (log (G.b : ℝ))
      (log (base : ℝ) + (offset : ℝ)) < log (G.b : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (max_lt hlogs hgt)
  exact (ne_of_lt hc) heq

end LogGrid

end Congest.FiniteEvaluation
