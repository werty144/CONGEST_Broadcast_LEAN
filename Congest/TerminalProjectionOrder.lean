import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! A cyclic ordering that changes between two colors at most twice. -/
namespace Congest.TerminalProjection

open scoped BigOperators
universe u

private theorem rotate_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    finRotate N i ≠ i := by
  cases N with
  | zero => omega
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i
      rw [finRotate_last]
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    · have hv := coe_finRotate_of_ne_last hi
      intro heq
      rw [heq] at hv
      omega

private theorem rotate_threshold {N m : ℕ} (i : Fin N)
    (hchange : ¬ (i.val < m ↔ (finRotate N i).val < m)) :
    i.val = m - 1 ∨ i.val = N - 1 := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    by_cases hi : i = Fin.last n
    · right
      subst i
      simp
    · left
      have hv := coe_finRotate_of_ne_last hi
      by_contra hne
      apply hchange
      rw [hv]
      omega

/-- Every finite set with at least two elements admits a cyclic
permutation without fixed points whose two-color boundary has size ≤2. -/
theorem exists_two_color_cycle {I : Type u} [Fintype I] [DecidableEq I]
    (hI : 2 ≤ Fintype.card I) (color : I → Bool) :
    ∃ mate : Equiv.Perm I,
      (∀ i, mate i ≠ i) ∧
      (Finset.univ.filter fun i => color i ≠ color (mate i)).card ≤ 2 := by
  classical
  let p : I → Prop := fun i => color i = true
  let m := Fintype.card {i // p i}
  let n := Fintype.card {i // ¬p i}
  let left := Fintype.equivFin {i // p i}
  let right := Fintype.equivFin {i // ¬p i}
  let order : I ≃ Fin (m + n) := (Equiv.sumCompl p).symm.trans
    ((Equiv.sumCongr left right).trans finSumFinEquiv)
  have hc : Fintype.card I = m + n := by
    simpa using Fintype.card_congr order
  have horder (i : I) : (order i).val < m ↔ color i = true := by
    by_cases hp : p i
    · have heq : order i = Fin.castAdd n (left ⟨i, hp⟩) := by
        simp [order, Equiv.sumCompl_apply_symm_of_pos p i hp]
        rfl
      rw [heq]
      simp only [Fin.coe_castAdd]
      exact ⟨fun _ => hp, fun _ => (left ⟨i, hp⟩).isLt⟩
    · have heq : order i = Fin.natAdd m (right ⟨i, hp⟩) := by
        simp [order, Equiv.sumCompl_apply_symm_of_neg p i hp]
        rfl
      rw [heq]
      simp only [Fin.coe_natAdd]
      constructor
      · omega
      · intro h
        exact (hp h).elim
  let mate : Equiv.Perm I := order.trans ((finRotate (m + n)).trans order.symm)
  have hmate (i : I) : order (mate i) = finRotate (m + n) (order i) := by
    simp [mate]
  refine ⟨mate, ?_, ?_⟩
  · intro i heq
    have h := congrArg order heq
    rw [hmate] at h
    exact rotate_ne_self (by omega) (order i) h
  · let changes := Finset.univ.filter fun i => color i ≠ color (mate i)
    have hbound : changes.card ≤ ({m - 1, m + n - 1} : Finset ℕ).card := by
      apply Finset.card_le_card_of_injOn (fun i => (order i).val)
      · intro i hi
        have hdiff := (Finset.mem_filter.mp hi).2
        have hnot : ¬ ((order i).val < m ↔ (finRotate (m + n) (order i)).val < m) := by
          intro h
          rw [← hmate] at h
          rw [horder, horder] at h
          apply hdiff
          cases hci : color i <;> cases hcj : color (mate i) <;> simp_all
        simpa using rotate_threshold (order i) hnot
      · intro i _ j _ heq
        exact order.injective (Fin.ext heq)
    have hcard : ({m - 1, m + n - 1} : Finset ℕ).card ≤ 2 := by
      calc
        _ ≤ 1 + ({m + n - 1} : Finset ℕ).card := Finset.card_insert_le _ _
        _ = 2 := by simp
    exact hbound.trans hcard

end Congest.TerminalProjection
