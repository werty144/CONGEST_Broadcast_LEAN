import Mathlib

/-!
The sparse game matrix constructed from a finite simple graph and disjoint
red/blue vertex sets. Its coordinates are actual non-blue-tail graph arcs
and actual red-node injection variables.
-/

namespace Congest.NetworkMatrix

open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Row (blue : Set V) := {v : V // v ∉ blue}
abbrev Arc (G : SimpleGraph V) (blue : Set V) :=
  {e : V × V // G.Adj e.1 e.2 ∧ e.1 ∉ blue}
abbrev Injection (red : Set V) := {v : V // v ∈ red}
abbrev Variable (G : SimpleGraph V) (red blue : Set V) := Arc G blue ⊕ Injection red

def delta {blue : Set V} (v : Row blue) (a : V) : ℝ := if v.val = a then 1 else 0

def matrix (G : SimpleGraph V) (red blue : Set V) (v : Row blue) : Variable G red blue → ℝ
  | .inl e => delta v e.val.1 - delta v e.val.2
  | .inr a => -delta v a.val

def upper (G : SimpleGraph V) (red blue : Set V) (r : ℝ) : Variable G red blue → ℝ
  | .inl _ => 4
  | .inr _ => r

def cost (G : SimpleGraph V) (red blue : Set V) (H : ℝ) : Variable G red blue → ℝ
  | .inl _ => 1/(8*H)
  | .inr _ => -1/2

theorem delta_nonneg {blue : Set V} (v : Row blue) (a : V) : 0 ≤ delta v a := by
  unfold delta
  split_ifs <;> norm_num

theorem abs_arc {G : SimpleGraph V} {red blue : Set V} (v : Row blue) (e : Arc G blue) :
    |matrix G red blue v (.inl e)| = delta v e.val.1+delta v e.val.2 := by
  have hne := G.ne_of_adj e.property.1
  unfold matrix delta
  by_cases h1 : v.val = e.val.1
  · have h2 : v.val ≠ e.val.2 := by intro h; exact hne (h1.symm.trans h)
    simp [h1, h2, hne]
  · by_cases h2 : v.val = e.val.2 <;> simp [h1, h2, hne, Ne.symm hne]

theorem abs_injection {G : SimpleGraph V} {red blue : Set V} (v : Row blue) (a : Injection red) :
    |matrix G red blue v (.inr a)| = delta v a.val := by
  rw [matrix, abs_neg, abs_of_nonneg (delta_nonneg _ _)]

theorem sum_delta (blue : Set V) (a : V) :
    (∑ v : Row blue, delta v a) = if a ∈ blue then 0 else 1 := by
  by_cases ha : a ∈ blue
  · have h : ∀ v : Row blue, delta v a = 0 := by
      intro v
      have hne : v.val ≠ a := by intro heq; exact v.property (heq.symm ▸ ha)
      simp [delta, hne]
    simp [h, ha]
  · let r : Row blue := ⟨a, ha⟩
    have h : ∀ v : Row blue, delta v a = if v = r then 1 else 0 := by
      intro v
      have heq : v.val = a ↔ v = r := by
        constructor
        · exact fun h => Subtype.ext h
        · exact fun h => congrArg Subtype.val h
      simp [delta, heq]
    simp [h, ha]

theorem column_arc {G : SimpleGraph V} {red blue : Set V} (e : Arc G blue) :
    (∑ v : Row blue, |matrix G red blue v (.inl e)|) =
      1 + if e.val.2 ∈ blue then 0 else 1 := by
  simp_rw [abs_arc, sum_add_distrib, sum_delta]
  simp [e.property.2]

theorem column_injection {G : SimpleGraph V} {red blue : Set V}
    (hdisjoint : Disjoint red blue) (a : Injection red) :
    (∑ v : Row blue, |matrix G red blue v (.inr a)|) = 1 := by
  have ha : a.val ∉ blue := Set.disjoint_left.mp hdisjoint a.property
  simp_rw [abs_injection, sum_delta]
  simp [ha]

theorem column_bounds (G : SimpleGraph V) (red blue : Set V)
    (hdisjoint : Disjoint red blue) (j : Variable G red blue) :
    0 < (∑ v : Row blue, |matrix G red blue v j|) ∧
      (∑ v : Row blue, |matrix G red blue v j|) ≤ 2 := by
  cases j with
  | inl e => rw [column_arc]; split_ifs <;> norm_num
  | inr a => rw [column_injection hdisjoint]; norm_num

def variableCode (G : SimpleGraph V) (red blue : Set V) : Variable G red blue → V × V
  | .inl e => e.val
  | .inr a => (a.val,a.val)

theorem variableCode_injective (G : SimpleGraph V) (red blue : Set V) :
    Function.Injective (variableCode G red blue) := by
  intro j j' h
  cases j with
  | inl e =>
    cases j' with
    | inl e' => exact congrArg Sum.inl (Subtype.ext h)
    | inr a =>
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact False.elim ((G.ne_of_adj e.property.1) (h1.trans h2.symm))
  | inr a =>
    cases j' with
    | inl e =>
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact False.elim ((G.ne_of_adj e.property.1) (h1.symm.trans h2))
    | inr a' => exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst h))

theorem variable_count (G : SimpleGraph V) (red blue : Set V) :
    Fintype.card (Variable G red blue) ≤ (Fintype.card V)^2 := by
  have h := Fintype.card_le_of_injective _ (variableCode_injective G red blue)
  simpa [Fintype.card_prod, pow_two] using h

theorem row_count (blue : Set V) : Fintype.card (Row blue) ≤ Fintype.card V :=
  Fintype.card_subtype_le _

theorem row_positive (G : SimpleGraph V) (red blue : Set V)
    (hneighbors : ∀ v : V, ∃ u, G.Adj v u) (v : Row blue) :
    0 < ∑ j : Variable G red blue, |matrix G red blue v j| := by
  obtain ⟨u, hu⟩ := hneighbors v.val
  let e : Arc G blue := ⟨(v.val,u),hu,v.property⟩
  have hterm : |matrix G red blue v (.inl e)| = 1 := by
    rw [abs_arc]
    have hne : v.val ≠ u := G.ne_of_adj hu
    simp [delta, e, hne]
  apply Finset.sum_pos' (fun j _ => abs_nonneg _)
  exact ⟨.inl e, Finset.mem_univ _, by rw [hterm]; norm_num⟩

theorem connected_neighbors [Nontrivial V] (G : SimpleGraph V) (hG : G.Connected) (v : V) :
    ∃ u, G.Adj v u := by
  have h := hG.preconnected.support_eq_univ
  have hv : v ∈ G.support := by rw [h]; exact Set.mem_univ _
  exact hv

theorem upper_bounds (G : SimpleGraph V) (red blue : Set V)
    {n r : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n) (j : Variable G red blue) :
    1 ≤ upper G red blue r j ∧ upper G red blue r j ≤ 4*n := by
  cases j <;> simp only [upper] <;> constructor <;> linarith

theorem cost_bound (G : SimpleGraph V) (red blue : Set V)
    {H : ℝ} (hH : 1 ≤ H) (j : Variable G red blue) : |cost G red blue H j| ≤ 1 := by
  cases j with
  | inl e =>
    change |1/(8*H)| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_one (by positivity)).mpr
    linarith
  | inr a => norm_num [cost]

abbrev RowSupport (G : SimpleGraph V) (red blue : Set V) (v : Row blue) :=
  {j : Variable G red blue // matrix G red blue v j ≠ 0}

def rowCode (G : SimpleGraph V) (red blue : Set V) (v : Row blue) : RowSupport G red blue v → V × Bool
  | ⟨.inl e, _⟩ => if e.val.1 = v.val then (e.val.2, false) else (e.val.1, true)
  | ⟨.inr a, _⟩ => (a.val, false)

def expandRow {blue : Set V} (v : Row blue) (p : V × Bool) : V × V :=
  if p.2 then (p.1,v.val) else (v.val,p.1)

theorem rowCode_expands (G : SimpleGraph V) (red blue : Set V) (v : Row blue)
    (j : RowSupport G red blue v) :
    expandRow v (rowCode G red blue v j) = variableCode G red blue j.val := by
  rcases j with ⟨j,hj⟩
  cases j with
  | inl e =>
    by_cases h : e.val.1 = v.val
    · simp [rowCode, expandRow, variableCode, h]
      exact Prod.ext h.symm rfl
    · have h2 : e.val.2 = v.val := by
        by_contra h2
        have hv1 : v.val ≠ e.val.1 := Ne.symm h
        have hv2 : v.val ≠ e.val.2 := Ne.symm h2
        simp [matrix, delta, hv1, hv2] at hj
      simp [rowCode, expandRow, variableCode, h, h2]
      exact Prod.ext rfl h2.symm
  | inr a =>
    have ha : a.val = v.val := by
      by_contra h
      simp [matrix, delta, Ne.symm h] at hj
    simp [rowCode, expandRow, variableCode, ha]

theorem rowCode_injective (G : SimpleGraph V) (red blue : Set V) (v : Row blue) :
    Function.Injective (rowCode G red blue v) := by
  intro j j' h
  apply Subtype.ext
  apply variableCode_injective G red blue
  have he := congrArg (expandRow v) h
  simpa only [rowCode_expands] using he

theorem row_support_count (G : SimpleGraph V) (red blue : Set V) (v : Row blue) :
    Fintype.card (RowSupport G red blue v) ≤ 2*Fintype.card V := by
  have h := Fintype.card_le_of_injective _ (rowCode_injective G red blue v)
  simpa [Fintype.card_prod, Nat.mul_comm] using h

theorem abs_matrix_indicator (G : SimpleGraph V) (red blue : Set V) (v : Row blue)
    (j : Variable G red blue) :
    |matrix G red blue v j| = if matrix G red blue v j ≠ 0 then 1 else 0 := by
  cases j with
  | inl e =>
    have hne := G.ne_of_adj e.property.1
    unfold matrix delta
    by_cases h1 : v.val = e.val.1
    · simp [h1,hne]
    · by_cases h2 : v.val = e.val.2 <;> simp [h1,h2,hne,Ne.symm hne]
  | inr a => by_cases h : v.val = a.val <;> simp [matrix, delta, h]

theorem row_sum_eq (G : SimpleGraph V) (red blue : Set V) (v : Row blue) :
    (∑ j : Variable G red blue, |matrix G red blue v j|) =
      (Fintype.card (RowSupport G red blue v):ℝ) := by
  simp_rw [abs_matrix_indicator]
  rw [Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp

theorem row_bound (G : SimpleGraph V) (red blue : Set V) (v : Row blue) :
    (∑ j : Variable G red blue, |matrix G red blue v j|) ≤ 2*(Fintype.card V:ℝ) := by
  rw [row_sum_eq]
  exact_mod_cast row_support_count G red blue v

end
end Congest.NetworkMatrix
