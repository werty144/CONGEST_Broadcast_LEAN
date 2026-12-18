import Congest.ComputableProtocol

/-!
Uniform scalar recipes for the optimizer. The data-producing recipes below
take only n, a coordinate's capacity and cost, its own rational memory, and
the finitely many values supplied by its endpoints or incident neighbors.
The network matrix appears only in their correctness proofs.
-/

namespace Congest.LocalRecipes

open Finset
open NetworkMatrix ComputableGraph ComputableSteps ComputableLocality ComputableProtocol

/-- A graph-independent primal recipe. The four aggregate inputs are computed
from at most two endpoint values (one for an injection coordinate). -/
def primalRecipe (n : ℕ) (hn : 0 < n) (U cost base weight baseSquares queryLinear currentSquares : ℚ)
    (hUlo : 1 ≤ U) (hUhi : U ≤ 4 * n) (hbase : 0 < base) :
    Fin (RationalGrids.xCount n + 1) :=
  (RationalGrids.grid n hn U hUlo hUhi).responseIndex base
    ((3 * baseSquares - (queryLinear + cost) - 3 * currentSquares) / (96 * weight)) hbase

/-- A graph-independent dual recipe. The two finite index types enumerate
outgoing and incoming local neighbors; the injection terms are zero when
the vertex is not red. -/
def dualRecipe {O I : Type*} [Fintype O] [Fintype I]
    (n : ℕ) (baseY : ℚ) (outBase outQuery outCurrent : O → ℚ)
    (inBase inQuery inCurrent : I → ℚ) (injectionBase injectionQuery injectionCurrent : ℚ) :
    Fin (Grids.ySize n + 1) :=
  let z := (6 * ((∑ u, outBase u) + (∑ u, inBase u) + injectionBase) * baseY +
    ((∑ u, outQuery u) - (∑ u, inQuery u) - injectionQuery)) /
    (6 * ((∑ u, outCurrent u) + (∑ u, inCurrent u) + injectionCurrent))
  ⟨RationalGrids.dualIndex n z, Nat.lt_succ_of_le (RationalGrids.dualIndex_le n z)⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (red blue : Set V)
variable [DecidablePred (fun v => v ∈ red)] [DecidablePred (fun v => v ∈ blue)]

def rowValue (y : Row blue → ℚ) (a : V) : ℚ := if ha : a ∉ blue then y ⟨a, ha⟩ else 0
def rowWeight (a : V) : ℚ := if a ∉ blue then 1 else 0

theorem sum_deltaQ_mul (y : Row blue → ℚ) (a : V) :
    (∑ v : Row blue, deltaQ v a * y v) = rowValue blue y a := by
  by_cases ha : a ∉ blue
  · let r : Row blue := ⟨a, ha⟩
    have heq : ∀ v : Row blue, deltaQ v a * y v = if v = r then y r else 0 := by
      intro v
      by_cases hv : v = r
      · subst v
        simp [deltaQ, r]
      · have hva : v.val ≠ a := by intro h; exact hv (Subtype.ext h)
        simp [deltaQ, hva, hv]
    simp_rw [heq]
    simp [rowValue, ha, r]
  · have heq : ∀ v : Row blue, deltaQ v a = 0 := by
      intro v
      have hva : v.val ≠ a := by intro h; exact ha (h ▸ v.property)
      simp [deltaQ, hva]
    simp [rowValue, ha, heq]

theorem rowValue_square (y : Row blue → ℚ) (a : V) :
    rowValue blue (fun v => (y v)^2) a = (rowValue blue y a)^2 := by
  unfold rowValue
  split_ifs <;> norm_num

theorem rowValue_one (a : V) : rowValue blue (fun _ => 1) a = rowWeight blue a := by
  unfold rowValue rowWeight
  split_ifs <;> rfl

theorem abs_arcQ (v : Row blue) (e : Arc G blue) :
    |matrixQ G red blue v (.inl e)| = deltaQ v e.val.1 + deltaQ v e.val.2 := by
  have h : ((|matrixQ G red blue v (.inl e)| : ℚ) : ℝ) =
      ((deltaQ v e.val.1 + deltaQ v e.val.2 : ℚ) : ℝ) := by
    push_cast
    rw [cast_matrixQ, cast_deltaQ, cast_deltaQ]
    exact NetworkMatrix.abs_arc (G := G) (red := red) (blue := blue) (v := v) (e := e)
  exact_mod_cast h

theorem abs_injectionQ (v : Row blue) (a : Injection red) :
    |matrixQ G red blue v (.inr a)| = deltaQ v a.val := by
  have h : ((|matrixQ G red blue v (.inr a)| : ℚ) : ℝ) = (deltaQ v a.val : ℝ) := by
    push_cast
    rw [cast_matrixQ, cast_deltaQ]
    exact NetworkMatrix.abs_injection (G := G) (red := red) (blue := blue) (v := v) (a := a)
  exact_mod_cast h

theorem column_signed_arc (y : Row blue → ℚ) (e : Arc G blue) :
    (∑ v : Row blue, matrixQ G red blue v (.inl e) * y v) =
      rowValue blue y e.val.1 - rowValue blue y e.val.2 := by
  simp only [matrixQ, sub_mul, Finset.sum_sub_distrib, sum_deltaQ_mul]

theorem column_abs_arc (y : Row blue → ℚ) (e : Arc G blue) :
    (∑ v : Row blue, |matrixQ G red blue v (.inl e)| * y v) =
      rowValue blue y e.val.1 + rowValue blue y e.val.2 := by
  simp only [abs_arcQ, add_mul, Finset.sum_add_distrib, sum_deltaQ_mul]

theorem column_weight_arc (e : Arc G blue) :
    (∑ v : Row blue, |matrixQ G red blue v (.inl e)|) =
      rowWeight blue e.val.1 + rowWeight blue e.val.2 := by
  have h := column_abs_arc G red blue (fun _ => 1) e
  simpa only [mul_one, rowValue_one] using h

theorem column_signed_injection (y : Row blue → ℚ) (a : Injection red) :
    (∑ v : Row blue, matrixQ G red blue v (.inr a) * y v) = -rowValue blue y a.val := by
  simp only [matrixQ, neg_mul, Finset.sum_neg_distrib, sum_deltaQ_mul]

theorem column_abs_injection (y : Row blue → ℚ) (a : Injection red) :
    (∑ v : Row blue, |matrixQ G red blue v (.inr a)| * y v) = rowValue blue y a.val := by
  simp only [abs_injectionQ, sum_deltaQ_mul]

theorem column_weight_injection (a : Injection red) :
    (∑ v : Row blue, |matrixQ G red blue v (.inr a)|) = rowWeight blue a.val := by
  have h := column_abs_injection G red blue (fun _ => 1) a
  simpa only [mul_one, rowValue_one] using h

theorem nextX_arc_recipe (P : NetProblem G red blue)
    (hA : P.A = matrixQ G red blue) (base query : QState P) (y : Row blue → ℚ) (e : Arc G blue) :
    nextXIndex P base query y (.inl e) =
    primalRecipe P.n P.n_pos (P.U (.inl e)) (P.c (.inl e)) (base.x (.inl e))
      (rowWeight blue e.val.1 + rowWeight blue e.val.2)
      ((rowValue blue base.y e.val.1)^2 + (rowValue blue base.y e.val.2)^2)
      (rowValue blue query.y e.val.1 - rowValue blue query.y e.val.2)
      ((rowValue blue y e.val.1)^2 + (rowValue blue y e.val.2)^2)
      (P.lower (.inl e)) (P.upper (.inl e)) (base.x_pos (.inl e)) := by
  unfold nextXIndex primalRecipe Problem.grid
  congr 1
  unfold offset qGradX
  rw [hA, column_weight_arc, column_abs_arc, column_abs_arc, column_signed_arc]
  simp only [rowValue_square]

theorem nextX_injection_recipe (P : NetProblem G red blue)
    (hA : P.A = matrixQ G red blue) (base query : QState P) (y : Row blue → ℚ) (a : Injection red) :
    nextXIndex P base query y (.inr a) =
    primalRecipe P.n P.n_pos (P.U (.inr a)) (P.c (.inr a)) (base.x (.inr a))
      (rowWeight blue a.val) ((rowValue blue base.y a.val)^2)
      (-rowValue blue query.y a.val) ((rowValue blue y a.val)^2)
      (P.lower (.inr a)) (P.upper (.inr a)) (base.x_pos (.inr a)) := by
  unfold nextXIndex primalRecipe Problem.grid
  congr 1
  unfold offset qGradX
  rw [hA, column_weight_injection, column_abs_injection, column_abs_injection, column_signed_injection]
  simp only [rowValue_square]

abbrev IncomingNeighbor (v : Row blue) := {u : Neighbor G v.val // u.val ∉ blue}

def outgoing (v : Row blue) (u : Neighbor G v.val) : Arc G blue :=
  ⟨(v.val, u.val), u.property, v.property⟩

def incoming (v : Row blue) (u : IncomingNeighbor G blue v) : Arc G blue :=
  ⟨(u.val.val, v.val), G.symm u.val.property, u.property⟩

theorem outgoing_injective (v : Row blue) : Function.Injective (outgoing G blue v) := by
  intro u u' h
  apply Subtype.ext
  exact congrArg (fun e : Arc G blue => e.val.2) h

theorem incoming_injective (v : Row blue) : Function.Injective (incoming G blue v) := by
  intro u u' h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun e : Arc G blue => e.val.1) h

theorem sum_at_tail (v : Row blue) (f : Arc G blue → ℚ) :
    (∑ e : Arc G blue, deltaQ v e.val.1 * f e) =
      ∑ u : Neighbor G v.val, f (outgoing G blue v u) := by
  symm
  apply Fintype.sum_of_injective (outgoing G blue v) (outgoing_injective G blue v)
  · intro e he
    have htail : v.val ≠ e.val.1 := by
      intro h
      apply he
      let u : Neighbor G v.val := ⟨e.val.2, by rw [h]; exact e.property.1⟩
      exact ⟨u, Subtype.ext (Prod.ext h rfl)⟩
    simp [deltaQ, htail]
  · intro u
    simp [deltaQ, outgoing]

theorem sum_at_head (v : Row blue) (f : Arc G blue → ℚ) :
    (∑ e : Arc G blue, deltaQ v e.val.2 * f e) =
      ∑ u : IncomingNeighbor G blue v, f (incoming G blue v u) := by
  symm
  apply Fintype.sum_of_injective (incoming G blue v) (incoming_injective G blue v)
  · intro e he
    have hhead : v.val ≠ e.val.2 := by
      intro h
      apply he
      let u : IncomingNeighbor G blue v :=
        ⟨⟨e.val.1, by rw [h]; exact G.symm e.property.1⟩, e.property.2⟩
      exact ⟨u, Subtype.ext (Prod.ext rfl h)⟩
    simp [deltaQ, hhead]
  · intro u
    simp [deltaQ, incoming]

def injectionValue (f : Variable G red blue → ℚ) (v : Row blue) : ℚ :=
  if hv : v.val ∈ red then f (.inr ⟨v.val, hv⟩) else 0

theorem sum_at_injection (v : Row blue) (f : Variable G red blue → ℚ) :
    (∑ a : Injection red, deltaQ v a.val * f (.inr a)) = injectionValue G red blue f v := by
  by_cases hv : v.val ∈ red
  · let a : Injection red := ⟨v.val, hv⟩
    have hterm : ∀ b : Injection red, deltaQ v b.val * f (.inr b) = if b = a then f (.inr a) else 0 := by
      intro b
      by_cases hb : b = a
      · subst b
        simp [deltaQ, a]
      · have hne : v.val ≠ b.val := by intro h; exact hb (Subtype.ext h.symm)
        simp [deltaQ, hne, hb]
    simp_rw [hterm]
    simp [injectionValue, hv, a]
  · have hterm : ∀ b : Injection red, deltaQ v b.val = 0 := by
      intro b
      have hne : v.val ≠ b.val := by intro h; exact hv (h.symm ▸ b.property)
      simp [deltaQ, hne]
    simp [hterm, injectionValue, hv]

theorem row_signed (v : Row blue) (f : Variable G red blue → ℚ) :
    (∑ j : Variable G red blue, matrixQ G red blue v j * f j) =
      (∑ u : Neighbor G v.val, f (.inl (outgoing G blue v u))) -
      (∑ u : IncomingNeighbor G blue v, f (.inl (incoming G blue v u))) -
      injectionValue G red blue f v := by
  rw [Fintype.sum_sum_type]
  simp only [matrixQ, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    sum_at_tail, sum_at_head, sum_at_injection]
  ring

theorem row_absolute (v : Row blue) (f : Variable G red blue → ℚ) :
    (∑ j : Variable G red blue, |matrixQ G red blue v j| * f j) =
      (∑ u : Neighbor G v.val, f (.inl (outgoing G blue v u))) +
      (∑ u : IncomingNeighbor G blue v, f (.inl (incoming G blue v u))) +
      injectionValue G red blue f v := by
  rw [Fintype.sum_sum_type]
  simp only [abs_arcQ, abs_injectionQ, add_mul, Finset.sum_add_distrib,
    sum_at_tail, sum_at_head, sum_at_injection]

theorem nextY_recipe (P : NetProblem G red blue) (hA : P.A = matrixQ G red blue)
    (base query : QState P) (x : Variable G red blue → ℚ) (v : Row blue) :
    nextYIndex P base query x v =
      dualRecipe P.n (base.y v)
        (fun u : Neighbor G v.val => base.x (.inl (outgoing G blue v u)))
        (fun u : Neighbor G v.val => query.x (.inl (outgoing G blue v u)))
        (fun u : Neighbor G v.val => x (.inl (outgoing G blue v u)))
        (fun u : IncomingNeighbor G blue v => base.x (.inl (incoming G blue v u)))
        (fun u : IncomingNeighbor G blue v => query.x (.inl (incoming G blue v u)))
        (fun u : IncomingNeighbor G blue v => x (.inl (incoming G blue v u)))
        (injectionValue G red blue base.x v) (injectionValue G red blue query.x v)
        (injectionValue G red blue x v) := by
  apply Fin.ext
  simp only [nextYIndex, dualRecipe]
  congr 1
  unfold rawY qSignalY
  rw [hA, row_absolute, row_absolute, row_signed]

end Congest.LocalRecipes
