import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Finite rooted trees represented by a parent function and a strictly
decreasing natural depth. These lemmas supply the counting and maximum
invariants of the explicit BFS echo protocol.
-/

namespace Congest.ConcreteBFS

noncomputable section
open scoped BigOperators

universe u

structure RootedTree (V : Type u) [Fintype V] [DecidableEq V] where
  root : V
  depth : V → ℕ
  parent : V → V
  radius : ℕ
  depth_root : depth root = 0
  depth_zero : ∀ v, depth v = 0 → v = root
  parent_root : parent root = root
  parent_depth : ∀ v, v ≠ root → depth (parent v) + 1 = depth v
  depth_bound : ∀ v, depth v ≤ radius

namespace RootedTree

variable {V : Type u} [Fintype V] [DecidableEq V] (tree : RootedTree V)

def children (v : V) : Finset V := Finset.univ.filter (fun w => w ≠ tree.root ∧ tree.parent w = v)

@[simp] theorem mem_children (v w : V) :
    w ∈ tree.children v ↔ w ≠ tree.root ∧ tree.parent w = v := by
  simp [children]

theorem child_depth {v w : V} (hw : w ∈ tree.children v) :
    tree.depth w = tree.depth v + 1 := by
  obtain ⟨hne,hparent⟩ := (tree.mem_children v w).mp hw
  simpa only [hparent] using (tree.parent_depth w hne).symm

theorem child_rank {v w : V} (hw : w ∈ tree.children v) :
    tree.radius - tree.depth w < tree.radius - tree.depth v := by
  have hd := tree.child_depth hw
  have hb := tree.depth_bound w
  omega

def count (v : V) : ℕ :=
  1 + ∑ w : {w // w ∈ tree.children v}, count w.val
termination_by tree.radius - tree.depth v
decreasing_by exact tree.child_rank w.property

theorem count_eq (v : V) :
    tree.count v = 1 + ∑ w ∈ tree.children v, tree.count w := by
  rw [count]
  simp only [Finset.sum_coe_sort]

theorem count_pos (v : V) : 0 < tree.count v := by
  rw [tree.count_eq v]
  omega

theorem child_count_le {v w : V} (hw : w ∈ tree.children v) :
    tree.count w ≤ tree.count v := by
  rw [tree.count_eq v]
  exact (Finset.single_le_sum (f := tree.count) (fun _ _ => Nat.zero_le _) hw).trans (Nat.le_add_left _ _)

/-- Each nonroot appears in exactly one child set. -/
theorem sum_children (f : V → ℕ) :
    ∑ v, ∑ w ∈ tree.children v, f w = ∑ w ∈ Finset.univ.erase tree.root, f w := by
  classical
  simp only [children,Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w, if w ≠ tree.root then f w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w = tree.root
      · subst w; simp
      · simp [hw]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext w
      simp [and_comm]

theorem count_root : tree.count tree.root = Fintype.card V := by
  have hall : ∑ v, tree.count v = Fintype.card V + ∑ w ∈ Finset.univ.erase tree.root, tree.count w := by
    calc
      ∑ v, tree.count v = ∑ v, (1 + ∑ w ∈ tree.children v, tree.count w) :=
        Finset.sum_congr rfl (fun v _ => tree.count_eq v)
      _ = Fintype.card V + ∑ w ∈ Finset.univ.erase tree.root, tree.count w := by
        rw [Finset.sum_add_distrib,tree.sum_children]
        simp
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset V) tree.count (Finset.mem_univ tree.root)
  omega

/-- Induction from the root, using the parent depth as the decreasing rank. -/
theorem induction_depth (P : V → Prop) (hroot : P tree.root)
    (hstep : ∀ v, v ≠ tree.root → P (tree.parent v) → P v) : ∀ v, P v := by
  intro v
  induction hdepth : tree.depth v using Nat.strong_induction_on generalizing v with
  | h d ih =>
      by_cases hv : v = tree.root
      · simpa only [hv] using hroot
      · apply hstep v hv
        have hp := tree.parent_depth v hv
        apply ih (tree.depth (tree.parent v)) (by omega) (tree.parent v) rfl

theorem count_le_card (v : V) : tree.count v ≤ Fintype.card V := by
  apply tree.induction_depth (fun v => tree.count v ≤ Fintype.card V)
  · rw [tree.count_root]
  · intro v hv ih
    exact (tree.child_count_le ((tree.mem_children _ _).mpr ⟨hv,rfl⟩)).trans ih

def maximum (v : V) : ℕ :=
  max (tree.depth v) ((tree.children v).attach.sup (fun w => maximum w.val))
termination_by tree.radius - tree.depth v
decreasing_by exact tree.child_rank w.property

theorem maximum_eq (v : V) :
    tree.maximum v = max (tree.depth v) ((tree.children v).sup tree.maximum) := by
  rw [maximum]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro w hw
    exact Finset.le_sup (f := tree.maximum) w.property
  · apply Finset.sup_le
    intro w hw
    exact Finset.le_sup (f := fun z : {w // w ∈ tree.children v} => tree.maximum z.val)
      (Finset.mem_attach _ ⟨w,hw⟩)

theorem depth_le_maximum (v : V) : tree.depth v ≤ tree.maximum v := by
  rw [tree.maximum_eq v]
  exact le_max_left _ _

theorem child_maximum_le {v w : V} (hw : w ∈ tree.children v) :
    tree.maximum w ≤ tree.maximum v := by
  rw [tree.maximum_eq v]
  exact (Finset.le_sup (f := tree.maximum) hw).trans (le_max_right _ _)

theorem maximum_le_radius (v : V) : tree.maximum v ≤ tree.radius := by
  induction hRank : tree.radius-tree.depth v using Nat.strong_induction_on generalizing v with
  | h rank ih =>
      rw [tree.maximum_eq]
      apply max_le (tree.depth_bound v)
      apply Finset.sup_le
      intro w hw
      exact ih (tree.radius-tree.depth w) (by have := tree.child_rank hw; omega) w rfl

theorem maximum_le_root (v : V) : tree.maximum v ≤ tree.maximum tree.root := by
  apply tree.induction_depth (fun v => tree.maximum v ≤ tree.maximum tree.root)
  · exact le_rfl
  · intro v hv ih
    exact (tree.child_maximum_le ((tree.mem_children _ _).mpr ⟨hv,rfl⟩)).trans ih

theorem maximum_root (hradius : tree.radius = Finset.univ.sup tree.depth) :
    tree.maximum tree.root = tree.radius := by
  apply le_antisymm (tree.maximum_le_radius tree.root)
  rw [hradius]
  apply Finset.sup_le
  intro v _
  exact (tree.depth_le_maximum v).trans (tree.maximum_le_root v)

end RootedTree
end
end Congest.ConcreteBFS
