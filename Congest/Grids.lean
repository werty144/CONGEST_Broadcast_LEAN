import Congest.ApproximateSteps

/-!
A finite rational grid realizing the error requirements of Lemma C.14.
Uniform grids are used here. Their indices still have O(log n) bits, and
the same numerical accuracy and endpoint preservation requirements hold.
The geometric grid in the PDF is not needed for the theorem's asymptotic bound.
-/

namespace Congest.Grids

open Real
noncomputable section

def index (a b : ℝ) (N : ℕ) (x : ℝ) : ℕ := ⌊(N:ℝ)*(x-a)/(b-a)⌋₊

def decode (a b : ℝ) (N i : ℕ) : ℝ := a+(b-a)*(i:ℝ)/(N:ℝ)

def round (a b : ℝ) (N : ℕ) (x : ℝ) : ℝ := decode a b N (index a b N x)

theorem index_le {a b x : ℝ} {N : ℕ} (hab : a < b) (hx : a ≤ x ∧ x ≤ b) :
    index a b N x ≤ N := by
  apply Nat.floor_le_of_le
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  exact mul_le_mul_of_nonneg_left (by linarith : x-a ≤ b-a) (Nat.cast_nonneg N)

theorem round_mem {a b x : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (hx : a ≤ x ∧ x ≤ b) : a ≤ round a b N x ∧ round a b N x ≤ x := by
  have hwidth : 0 < b-a := sub_pos.mpr hab
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hxa : 0 ≤ x-a := sub_nonneg.mpr hx.1
  have ht : 0 ≤ (N:ℝ)*(x-a)/(b-a) := by positivity
  have hf := Nat.floor_le ht
  have hbound := (le_div_iff₀ hwidth).mp hf
  unfold round decode
  constructor
  · have hq : 0 ≤ (b-a)*(index a b N x:ℝ)/(N:ℝ) := by positivity
    linarith
  · have hd : (b-a)*(index a b N x:ℝ)/(N:ℝ) ≤ x-a := by
      apply (div_le_iff₀ hNpos).mpr
      change (b-a)*(⌊(N:ℝ)*(x-a)/(b-a)⌋₊:ℝ) ≤ (x-a)*(N:ℝ)
      nlinarith
    linarith

theorem round_error {a b x : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N)
    (hx : a ≤ x ∧ x ≤ b) : |round a b N x-x| ≤ (b-a)/(N:ℝ) := by
  have hwidth : 0 < b-a := sub_pos.mpr hab
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hmem := round_mem hab hN hx
  rw [abs_of_nonpos (sub_nonpos.mpr hmem.2)]
  have hf := Nat.lt_floor_add_one ((N:ℝ)*(x-a)/(b-a))
  have hbound := (div_lt_iff₀ hwidth).mp hf
  have heq : round a b N x*(N:ℝ) = a*(N:ℝ)+(b-a)*(index a b N x:ℝ) := by
    unfold round decode
    field_simp
  apply (le_div_iff₀ hNpos).mpr
  change (N:ℝ)*(x-a) < ((index a b N x:ℝ)+1)*(b-a) at hbound
  nlinarith

theorem round_left (a b : ℝ) (N : ℕ) : round a b N a = a := by
  simp [round, decode, index]

theorem round_right {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) : round a b N b = b := by
  have hw : b-a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hNne : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hN)
  simp [round, decode, index, mul_div_cancel_right₀ _ hw, Nat.floor_natCast, hNne]

/-- A real grid point is a rational when the endpoints are rational. -/
theorem decode_rational (a b : ℚ) (N i : ℕ) :
    decode (a:ℝ) (b:ℝ) N i = ((a+(b-a)*(i:ℚ)/(N:ℚ):ℚ):ℝ) := by
  unfold decode
  norm_cast

theorem log_round_error {a b x ρ : ℝ} {N : ℕ} (ha : 0 < a) (hab : a < b) (hN : 0 < N)
    (hx : a ≤ x ∧ x ≤ b) (hstep : (b-a)/(N:ℝ) ≤ a*ρ) :
    |log (round a b N x)-log x| ≤ ρ := by
  have hr := round_mem hab hN hx
  have hxp : 0 < x := ha.trans_le hx.1
  have hrp : 0 < round a b N x := ha.trans_le hr.1
  have hlog := Regularizer.log_sub_upper hxp hrp
  have hmono := Real.log_le_log hrp hr.2
  rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
  have herr := round_error hab hN hx
  rw [abs_of_nonpos (sub_nonpos.mpr hr.2)] at herr
  have hdiv : (x-round a b N x)/(round a b N x) ≤ (x-round a b N x)/a :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hr.2) ha hr.1
  have hf : (x-round a b N x)/a ≤ ρ := by
    apply (div_le_iff₀ ha).mpr
    nlinarith
  linarith

def rho (n : ℕ) : ℝ := 1/(262144*(n:ℝ)^3)
def nu (n : ℕ) : ℝ := 1/(64*(n:ℝ)^4)
def xSize (n : ℕ) : ℕ := 67108864*n^8
def ySize (n : ℕ) : ℕ := 524288*n^3

theorem rho_pos {n : ℕ} (hn : 0 < n) : 0 < rho n := by unfold rho; positivity
theorem nu_pos {n : ℕ} (hn : 0 < n) : 0 < nu n := by unfold nu; positivity
theorem xSize_pos {n : ℕ} (hn : 0 < n) : 0 < xSize n := by unfold xSize; positivity
theorem ySize_pos {n : ℕ} (hn : 0 < n) : 0 < ySize n := by unfold ySize; positivity

theorem x_mesh {n : ℕ} {U : ℝ} (hn : 0 < n) (hU : U ≤ 4*n) :
    (U-nu n)/(xSize n:ℝ) ≤ nu n*rho n := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hν := nu_pos hn
  have hstep : (4*(n:ℝ))/(xSize n:ℝ) = nu n*rho n := by
    unfold xSize nu rho
    push_cast
    field_simp
    <;> ring
  rw [← hstep]
  apply div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem y_mesh {n : ℕ} (hn : 0 < n) : (1-(-1):ℝ)/(ySize n:ℝ) = rho n := by
  unfold ySize rho
  push_cast
  field_simp
  <;> ring

/-- Explicit finite rounding maps, satisfying every analytic requirement used
by the rounded alternating algorithm. -/
def rounding {V J : Type*} (n : ℕ) (hn : 0 < n) (U : J → ℝ)
    (hlo : ∀ j, nu n < U j) (hhi : ∀ j, U j ≤ 4*n) :
    ApproximateSteps.Rounding (V := V) (nu n) (rho n) U where
  roundX j := round (nu n) (U j) (xSize n)
  roundY _ := round (-1) 1 (ySize n)
  x_mem j z hz := by
    have h := round_mem (hlo j) (xSize_pos hn) hz
    exact ⟨h.1, h.2.trans hz.2⟩
  y_mem v z hz := by
    have hz' := abs_le.mp hz
    have h := round_mem (by norm_num : (-1:ℝ) < 1) (ySize_pos hn) hz'
    exact abs_le.mpr ⟨h.1, h.2.trans hz'.2⟩
  x_error j z hz := log_round_error (nu_pos hn) (hlo j) (xSize_pos hn) hz (x_mesh hn (hhi j))
  y_error v z hz := by
    have h := round_error (by norm_num : (-1:ℝ) < 1) (ySize_pos hn) (abs_le.mp hz)
    rwa [y_mesh hn] at h
  x_left j := round_left _ _ _
  x_right j := round_right (hlo j) (xSize_pos hn)
  y_left v := round_left _ _ _
  y_right v := round_right (by norm_num) (ySize_pos hn)

/-- The exact wire representation is a grid index of at most this polynomial size. -/
theorem rounding_x_index {n : ℕ} (hn : 0 < n) {U z : ℝ}
    (hU : nu n < U) (hz : nu n ≤ z ∧ z ≤ U) :
    index (nu n) U (xSize n) z < 67108864*n^8+1 := by
  have h := index_le (N := xSize n) hU hz
  unfold xSize at h ⊢
  omega

theorem rounding_y_index {n : ℕ} {z : ℝ} (hz : |z| ≤ 1) :
    index (-1) 1 (ySize n) z < 524288*n^3+1 := by
  have h := index_le (N := ySize n) (by norm_num : (-1:ℝ) < 1) (abs_le.mp hz)
  unfold ySize at h ⊢
  omega

end
end Congest.Grids
