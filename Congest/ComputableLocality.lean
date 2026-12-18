import Congest.ComputableSteps

/-!
The rational program uses only incident coordinates, and its wire values are
finite grid indices. Local rational arithmetic is not transmitted.
-/

namespace Congest.ComputableLocality

open Finset
open ComputableSteps

variable {V J : Type*} [Fintype V] [Fintype J]

theorem weighted_sum_local {ι : Type*} [Fintype ι] (a x y : ι → ℚ)
    (h : ∀ i, a i ≠ 0 → x i = y i) :
    (∑ i, a i * x i) = ∑ i, a i * y i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = 0
  · simp only [hi, zero_mul]
  · rw [h i hi]

theorem abs_sum_local {ι : Type*} [Fintype ι] (a x y : ι → ℚ)
    (h : ∀ i, a i ≠ 0 → x i = y i) :
    (∑ i, |a i| * x i) = ∑ i, |a i| * y i := by
  apply weighted_sum_local
  intro i hi
  exact h i (fun heq => hi (by simp [heq]))

/-- Computing an edge-variable response needs its own base variable and the
incident dual coordinates of the base, query, and alternating iterate. -/
theorem nextX_local (P : Problem V J) (base base' query query' : QState P)
    (y y' : V → ℚ) (j : J)
    (hx : base.x j = base'.x j)
    (hb : ∀ v, P.A v j ≠ 0 → base.y v = base'.y v)
    (hq : ∀ v, P.A v j ≠ 0 → query.y v = query'.y v)
    (hy : ∀ v, P.A v j ≠ 0 → y v = y' v) :
    nextX P base query y j = nextX P base' query' y' j := by
  have hs0 := abs_sum_local (fun v => P.A v j) (fun v => (base.y v)^2)
    (fun v => (base'.y v)^2) (fun v hv => by dsimp; rw [hb v hv])
  have hs1 := weighted_sum_local (fun v => P.A v j) query.y query'.y hq
  have hs2 := abs_sum_local (fun v => P.A v j) (fun v => (y v)^2)
    (fun v => (y' v)^2) (fun v hv => by dsimp; rw [hy v hv])
  have ho : offset P base query y j = offset P base' query' y' j := by
    unfold offset qGradX
    rw [hs0, hs1, hs2]
  simp only [nextX, hx, ho]

/-- Computing a node response needs its own base dual coordinate and the
incident primal coordinates of the base, query, and current primal response. -/
theorem nextY_local (P : Problem V J) (base base' query query' : QState P)
    (x x' : J → ℚ) (v : V)
    (hy : base.y v = base'.y v)
    (hb : ∀ j, P.A v j ≠ 0 → base.x j = base'.x j)
    (hq : ∀ j, P.A v j ≠ 0 → query.x j = query'.x j)
    (hx : ∀ j, P.A v j ≠ 0 → x j = x' j) :
    nextY P base query x v = nextY P base' query' x' v := by
  have hs0 := abs_sum_local (P.A v) base.x base'.x hb
  have hs1 := weighted_sum_local (P.A v) query.x query'.x hq
  have hs2 := abs_sum_local (P.A v) x x' hx
  unfold nextY rawY qSignalY
  rw [hs0, hs1, hs2, hy]

/-- The actual computed primal message is a finite index. -/
def nextXIndex (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) :
    Fin (RationalGrids.xCount P.n + 1) :=
  (P.grid j).responseIndex (base.x j) (offset P base query y j) (base.x_pos j)

theorem nextXIndex_local (P : Problem V J) (base base' query query' : QState P)
    (y y' : V → ℚ) (j : J)
    (hx : base.x j = base'.x j)
    (hb : ∀ v, P.A v j ≠ 0 → base.y v = base'.y v)
    (hq : ∀ v, P.A v j ≠ 0 → query.y v = query'.y v)
    (hy : ∀ v, P.A v j ≠ 0 → y v = y' v) :
    nextXIndex P base query y j = nextXIndex P base' query' y' j := by
  have hs0 := abs_sum_local (fun v => P.A v j) (fun v => (base.y v)^2)
    (fun v => (base'.y v)^2) (fun v hv => by dsimp; rw [hb v hv])
  have hs1 := weighted_sum_local (fun v => P.A v j) query.y query'.y hq
  have hs2 := abs_sum_local (fun v => P.A v j) (fun v => (y v)^2)
    (fun v => (y' v)^2) (fun v hv => by dsimp; rw [hy v hv])
  have ho : offset P base query y j = offset P base' query' y' j := by
    unfold offset qGradX
    rw [hs0, hs1, hs2]
  simp only [nextXIndex, hx, ho]

theorem nextX_decode (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) :
    RationalGrids.decode (RationalGrids.nu P.n) (P.U j) (RationalGrids.xCount P.n)
      (nextXIndex P base query y j).val = nextX P base query y j := rfl

def nextYIndex (P : Problem V J) (base query : QState P) (x : J → ℚ) (v : V) :
    Fin (Grids.ySize P.n + 1) :=
  ⟨RationalGrids.dualIndex P.n (rawY P base query x v),
    Nat.lt_succ_of_le (RationalGrids.dualIndex_le P.n _)⟩

theorem nextYIndex_local (P : Problem V J) (base base' query query' : QState P)
    (x x' : J → ℚ) (v : V)
    (hy : base.y v = base'.y v)
    (hb : ∀ j, P.A v j ≠ 0 → base.x j = base'.x j)
    (hq : ∀ j, P.A v j ≠ 0 → query.x j = query'.x j)
    (hx : ∀ j, P.A v j ≠ 0 → x j = x' j) :
    nextYIndex P base query x v = nextYIndex P base' query' x' v := by
  have hs0 := abs_sum_local (P.A v) base.x base'.x hb
  have hs1 := weighted_sum_local (P.A v) query.x query'.x hq
  have hs2 := abs_sum_local (P.A v) x x' hx
  apply Fin.ext
  simp only [nextYIndex]
  unfold rawY qSignalY
  rw [hs0, hs1, hs2, hy]

theorem nextY_decode (P : Problem V J) (base query : QState P) (x : J → ℚ) (v : V) :
    RationalGrids.decode (-1) 1 (Grids.ySize P.n)
      (nextYIndex P base query x v).val = nextY P base query x v := rfl

theorem x_index_size (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) :
    (nextXIndex P base query y j).val < 268435456 * P.n^8 + 1 := by
  simpa only [RationalGrids.xCount, Grids.xSize, ← Nat.mul_assoc, Nat.reduceMul] using
    (nextXIndex P base query y j).isLt

theorem y_index_size (P : Problem V J) (base query : QState P) (x : J → ℚ) (v : V) :
    (nextYIndex P base query x v).val < 524288 * P.n^3 + 1 :=
  (nextYIndex P base query x v).isLt

/-- Final coordinates are transmitted on the delta grid, after local
averaging and downward rounding. -/
def outputIndex (P : Problem V J) (H : ℕ) (j : J) : ℕ :=
  (Int.floor (averageX P (Parameters.iterations P.n H) j / outputDelta P.n)).toNat

theorem output_decode (P : Problem V J) (H : ℕ) (hH : 0 < H) (j : J) :
    outputDelta P.n * (outputIndex P H j : ℚ) = optimize P H j := by
  have hδ : (0 : ℚ) < outputDelta P.n := by unfold outputDelta; have := P.n_pos; positivity
  have h := (optimize_feasible P H hH j).1
  have hzR : (0 : ℚ) ≤ (Int.floor
      (averageX P (Parameters.iterations P.n H) j / outputDelta P.n) : ℚ) :=
    nonneg_of_mul_nonneg_right h hδ
  have hz : 0 ≤ Int.floor
      (averageX P (Parameters.iterations P.n H) j / outputDelta P.n) := by exact_mod_cast hzR
  unfold outputIndex optimize
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hz

theorem output_index_bound (P : Problem V J) (H : ℕ) (hH : 0 < H) (j : J) :
    outputIndex P H j ≤ 4096 * P.n^5 := by
  have hδ : (0 : ℚ) < outputDelta P.n := by unfold outputDelta; have := P.n_pos; positivity
  have hn : (P.n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt P.n_pos
  have heq : outputDelta P.n * (4096 * (P.n : ℚ)^5) = 4 * (P.n : ℚ) := by
    unfold outputDelta
    field_simp
    <;> ring
  have hcap : optimize P H j ≤ 4 * (P.n : ℚ) :=
    (optimize_feasible P H hH j).2.trans (P.upper j)
  have hi : (outputIndex P H j : ℚ) ≤ 4096 * (P.n : ℚ)^5 := by
    apply (mul_le_mul_left hδ).mp
    rw [output_decode P H hH j, heq]
    exact hcap
  exact_mod_cast hi

end Congest.ComputableLocality
