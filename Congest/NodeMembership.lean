import Congest.NodeAttempt
import Congest.NodePhaseProbability
import Congest.HierarchyKernel

/-! The analyzed remaining set read from the actual per-node membership bit. -/

namespace Congest.NodeMembership

open NetworkProgram NetworkProgram.Program
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {k bits : ℕ}

def members (state : Global G (NodeAttempt.State Id k bits)) : Finset Id :=
  Finset.univ.filter (fun v => (state v).member = true)

@[simp] theorem mem_members (state : Global G (NodeAttempt.State Id k bits)) (v : Id) :
    v ∈ members G state ↔ (state v).member = true := by simp [members]

def sourceFlags (source : Id) (state : Global G (NodeAttempt.State Id k bits)) : Prop :=
  ∀ v, (state v).source = decide (v = source)

def sourceMember (source : Id) (state : Global G (NodeAttempt.State Id k bits)) : Prop :=
  (state source).member = true

def Valid (source : Id) (state : Global G (NodeAttempt.State Id k bits)) : Prop :=
  sourceFlags G source state ∧ sourceMember G source state

def asHierarchy (source : Id) (state : Global G (NodeAttempt.State Id k bits))
    (hsource : sourceMember G source state) : HierarchyKernel.State source :=
  ⟨members G state,(mem_members G state source).mpr hsource⟩

def count (source : Id) (state : Global G (NodeAttempt.State Id k bits)) : ℕ :=
  ((members G state).erase source).card

theorem count_le (source : Id) (state : Global G (NodeAttempt.State Id k bits)) :
    count G source state ≤ Fintype.card Id := Finset.card_le_univ _

theorem count_eq_remaining (source : Id) (state : Global G (NodeAttempt.State Id k bits))
    (hs : sourceMember G source state) :
    count G source state = HierarchyKernel.remaining (asHierarchy G source state hs) := by
  rw [count,Finset.card_erase_of_mem ((mem_members G state source).mpr hs)]
  rfl

theorem count_eq_filter (source : Id) (state : Global G (NodeAttempt.State Id k bits)) :
    count G source state =
      (Finset.univ.filter (fun v => (state v).member = true ∧ v ≠ source)).card := by
  unfold count
  congr 1
  ext v
  simp only [Finset.mem_erase,mem_members,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_comm

theorem count_zero (source : Id) (state : Global G (NodeAttempt.State Id k bits)) :
    count G source state = 0 ↔ ∀ v, (state v).member = true → v = source := by
  rw [count,Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem]
  constructor
  · intro h v hv
    by_contra hs
    exact h v (Finset.mem_erase.mpr ⟨hs,(mem_members G state v).mpr hv⟩)
  · intro h v hv
    obtain ⟨hs,hm⟩ := Finset.mem_erase.mp hv
    exact hs (h v ((mem_members G state v).mp hm))

theorem phaseInput_eq (source : Id) (state : Global G (NodeAttempt.State Id k bits))
    (hv : Valid G source state) :
    (fun v => NodeAttempt.phaseInput (view G v) (state v)) =
      NodePhaseProbability.statusFrom source
        (Subtype.val : HierarchyKernel.NonSource (asHierarchy G source state hv.2) → Id) := by
  funext v
  change NodePhase.Status.mk _ _ = NodePhase.Status.mk _ _
  congr 1
  · apply Bool.eq_iff_iff.mpr
    change (state v).member = true ↔
      decide (v = source ∨ ∃ o : HierarchyKernel.NonSource (asHierarchy G source state hv.2), o.val = v) = true
    rw [decide_eq_true_eq]
    constructor
    · intro hm
      by_cases hs : v = source
      · exact Or.inl hs
      · exact Or.inr ⟨⟨v,(mem_members G state v).mpr hm,hs⟩,rfl⟩
    · rintro (rfl | ⟨o,rfl⟩)
      · exact hv.2
      · exact (mem_members G state o.val).mp o.property.1
  · exact hv.1 v

end Congest.NodeMembership
