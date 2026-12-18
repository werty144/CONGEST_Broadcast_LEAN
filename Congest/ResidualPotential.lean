import Congest.ResidualCirculation
import Congest.TemporalEdgeSums

namespace Congest.ShortSourcePaths

open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s t : V} {Q : ℤ}

namespace IntegralCertificate

variable (C : IntegralCertificate G s t Q)

theorem flow_le_one (x y : V) : C.flow x y ≤ 1 := by
  have h := C.cap x y
  split_ifs at h <;> omega

theorem flow_zero (x y : V) (h : ¬ G.Adj x y) : C.flow x y = 0 := by
  have hc := C.cap x y
  simpa [h] using hc

theorem pair_flow_le_one (x y : V) : C.flow x y + C.flow y x ≤ 1 := by
  have hx := C.flow_le_one x y
  have hy := C.flow_le_one y x
  by_cases hp : 0 < C.flow x y
  · have hinc := C.used x y hp
    by_cases hq : 0 < C.flow y x
    · have hdec := C.used y x hq
      omega
    · omega
  · omega

theorem pair_gap (x y : V) (hxy : G.Adj x y) :
    max (|C.potential x - C.potential y| - 1) 0 =
      (C.flow x y : ℤ) * (C.potential y - C.potential x - 1) +
      (C.flow y x : ℤ) * (C.potential x - C.potential y - 1) := by
  have hx := C.flow_le_one x y
  have hy := C.flow_le_one y x
  by_cases hp : C.flow x y = 0
  · by_cases hq : C.flow y x = 0
    · have h1 := C.unused x y hxy hp
      have h2 := C.unused y x hxy.symm hq
      simp only [hp, hq, Nat.cast_zero, zero_mul, zero_add]
      have ha : |C.potential x - C.potential y| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
      omega
    · have hone : C.flow y x = 1 := by omega
      have hinc := C.used y x (by omega)
      simp only [hp, hone, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add]
      rw [abs_of_nonneg (by omega), max_eq_left (by omega)]
  · have hone : C.flow x y = 1 := by omega
    have hinc := C.used x y (by omega)
    have hq : C.flow y x = 0 := by have := C.pair_flow_le_one x y; omega
    simp only [hone, hq, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    rw [abs_of_nonpos (by omega), max_eq_left (by omega)]
    ring

/-- Discrete integration by parts for an integral flow. -/
theorem sum_flow_potential :
    (∑ x, ∑ y, (C.flow x y : ℤ) * (C.potential y - C.potential x)) =
      (C.amount : ℤ) * Q := by
  have hsum :
      (∑ x, ∑ y, (C.flow x y : ℤ) * (C.potential x - C.potential y)) =
      ∑ x, ((if x = s then (C.amount : ℤ) else 0) -
        (if x = t then (C.amount : ℤ) else 0)) * C.potential x := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun x y => (C.flow x y : ℤ) * C.potential y),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, C.balance]
  have hright :
      (∑ x, ((if x = s then (C.amount : ℤ) else 0) -
        (if x = t then (C.amount : ℤ) else 0)) * C.potential x) =
      (C.amount : ℤ) * C.potential s - (C.amount : ℤ) * C.potential t := by
    simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  rw [hright] at hsum
  have hneg :
      (∑ x, ∑ y, (C.flow x y : ℤ) * (C.potential y - C.potential x)) =
      -(∑ x, ∑ y, (C.flow x y : ℤ) * (C.potential x - C.potential y)) := by
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hneg, hsum]
  nlinarith [C.amount_gap]

theorem sum_flow_gap :
    (∑ x, ∑ y, (C.flow x y : ℤ) * (C.potential y - C.potential x - 1)) =
      (C.amount : ℤ) * Q - ∑ x, ∑ y, (C.flow x y : ℤ) := by
  have h := C.sum_flow_potential
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  omega

end IntegralCertificate

/-- Clipping to an interval cannot increase any distance. -/
def clip (Q x : ℤ) : ℤ := max 0 (min Q x)

theorem clip_bounds {Q x : ℤ} (hQ : 0 ≤ Q) :
    0 ≤ clip Q x ∧ clip Q x ≤ Q := by
  dsimp [clip]
  omega

theorem clip_nonexpansive (Q x y : ℤ) :
    |clip Q x - clip Q y| ≤ |x - y| := by
  by_cases hxy : x ≤ y
  · have hc : clip Q x ≤ clip Q y := by dsimp [clip]; omega
    rw [abs_of_nonpos (sub_nonpos.mpr hc), abs_of_nonpos (sub_nonpos.mpr hxy)]
    dsimp [clip]
    omega
  · have hc : clip Q y ≤ clip Q x := by dsimp [clip]; omega
    rw [abs_of_nonneg (sub_nonneg.mpr hc), abs_of_nonneg (by omega)]
    dsimp [clip]
    omega

@[simp] theorem clip_zero {Q : ℤ} (hQ : 0 ≤ Q) : clip Q 0 = 0 := by
  simp [clip, hQ]

theorem clip_of_ge {Q x : ℤ} (hQ : 0 ≤ Q) (hx : Q ≤ x) : clip Q x = Q := by
  simp [clip, min_eq_left hx, max_eq_right hQ]

namespace IntegralCertificate

theorem total_gap (C : IntegralCertificate G s t Q) :
    (∑ e : TemporalCuts.UEdge G,
      max (|C.potential e.val.1 - C.potential e.val.2| - 1) 0) =
      (C.amount : ℤ) * Q - ∑ x, ∑ y, (C.flow x y : ℤ) := by
  calc
    _ = ∑ e : TemporalCuts.UEdge G,
        ((C.flow e.val.1 e.val.2 : ℤ) *
          (C.potential e.val.2 - C.potential e.val.1 - 1) +
        (C.flow e.val.2 e.val.1 : ℤ) *
          (C.potential e.val.1 - C.potential e.val.2 - 1)) :=
      Finset.sum_congr rfl fun e _ => C.pair_gap _ _ e.property.1
    _ = ∑ x, ∑ y, (C.flow x y : ℤ) * (C.potential y - C.potential x - 1) := by
      symm
      apply TemporalCuts.sum_pairs G
      intro x y hxy
      simp [C.flow_zero x y hxy]
    _ = _ := C.sum_flow_gap

/-- A clipped residual potential is a temporal cut. -/
theorem cut_profit {T k : ℕ} (C : IntegralCertificate G s t ((T : ℤ) + 1))
    (hcut : TemporalCuts.IntegerCutCondition G s t T k) :
    (k : ℤ) ≤ (C.amount : ℤ) * ((T : ℤ) + 1) -
      ∑ x, ∑ y, (C.flow x y : ℤ) := by
  let a : V → ℤ := fun x => clip ((T : ℤ) + 1) (C.potential x - C.potential s)
  have hQ : 0 ≤ (T : ℤ) + 1 := by omega
  have hb : ∀ x, 0 ≤ a x ∧ a x ≤ (T : ℤ) + 1 := fun x => clip_bounds hQ
  have hs : a s = 0 := by simp [a, clip_zero hQ]
  have ht : a t = (T : ℤ) + 1 := clip_of_ge hQ C.gap
  have hcut' := hcut a hb hs ht
  have hcap :
      (∑ e : TemporalCuts.UEdge G, max (|a e.val.1 - a e.val.2| - 1) 0) ≤
      ∑ e : TemporalCuts.UEdge G,
        max (|C.potential e.val.1 - C.potential e.val.2| - 1) 0 := by
    apply Finset.sum_le_sum
    intro e _
    apply max_le_max_right
    apply sub_le_sub_right
    have h := clip_nonexpansive ((T : ℤ) + 1)
      (C.potential e.val.1 - C.potential s) (C.potential e.val.2 - C.potential s)
    simpa only [a, sub_sub_sub_cancel_right] using h
  exact (hcut'.trans hcap).trans_eq C.total_gap

end IntegralCertificate

end Congest.ShortSourcePaths
