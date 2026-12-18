import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite ordered prefixes

An order-based representation of a finite simple path is convenient for
prefix shortening: a prefix is determined by its last vertex, and taking a
shorter prefix is just decreasing its rank.  The graph interpretation is
deliberately separate from the finite combinatorial argument.
-/

namespace Congest.PrefixSystem

universe u v

structure System (I : Type u) (A : Type v) [DecidableEq A] where
  vertices : I → Finset A
  rank : I → A → ℕ
  rank_injective : ∀ i, Set.InjOn (rank i) (vertices i : Set A)
  first : I → A
  first_mem : ∀ i, first i ∈ vertices i
  first_rank : ∀ i, rank i (first i) = 0
  first_private : ∀ i j, i ≠ j → first i ∉ vertices j
  last : I → A
  last_mem : ∀ i, last i ∈ vertices i
  rank_le_last : ∀ i a, a ∈ vertices i → rank i a ≤ rank i (last i)

namespace System

variable {I : Type u} {A : Type v} [DecidableEq I] [DecidableEq A]
variable (P : System I A)

def PrefixEnd := ∀ i, {a // a ∈ P.vertices i}

def full : P.PrefixEnd := fun i => ⟨P.last i,P.last_mem i⟩

def support (endpoints : P.PrefixEnd) (i : I) : Finset A :=
  (P.vertices i).filter fun a => P.rank i a ≤ P.rank i (endpoints i).val

@[simp] theorem mem_support (endpoints : P.PrefixEnd) (i : I) (a : A) :
    a ∈ P.support endpoints i ↔
      a ∈ P.vertices i ∧ P.rank i a ≤ P.rank i (endpoints i).val := by
  simp [support]

theorem support_subset (endpoints : P.PrefixEnd) (i : I) :
    P.support endpoints i ⊆ P.vertices i := Finset.filter_subset _ _

@[simp] theorem endpoint_mem (endpoints : P.PrefixEnd) (i : I) :
    (endpoints i).val ∈ P.support endpoints i := by
  exact Finset.mem_filter.mpr ⟨(endpoints i).property,le_rfl⟩

@[simp] theorem first_mem_support (endpoints : P.PrefixEnd) (i : I) :
    P.first i ∈ P.support endpoints i := by
  exact Finset.mem_filter.mpr ⟨P.first_mem i,by rw [P.first_rank]; omega⟩

@[simp] theorem support_full (i : I) : P.support P.full i = P.vertices i := by
  ext a
  constructor
  · exact fun ha => (P.mem_support P.full i a).mp ha |>.1
  · intro ha
    exact Finset.mem_filter.mpr ⟨ha,P.rank_le_last i a ha⟩

def Shortens (old new : P.PrefixEnd) : Prop :=
  ∀ i, P.rank i (new i).val ≤ P.rank i (old i).val

theorem Shortens.refl (endpoints : P.PrefixEnd) : P.Shortens endpoints endpoints :=
  fun _ => le_rfl

theorem Shortens.trans {first second third : P.PrefixEnd}
    (hfirst : P.Shortens first second) (hsecond : P.Shortens second third) :
    P.Shortens first third := fun i => (hsecond i).trans (hfirst i)

theorem support_mono {old new : P.PrefixEnd} (h : P.Shortens old new) (i : I) :
    P.support new i ⊆ P.support old i := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨((P.mem_support new i a).mp ha).1,
    ((P.mem_support new i a).mp ha).2.trans (h i)⟩

theorem shortens_full (endpoints : P.PrefixEnd) : P.Shortens P.full endpoints := by
  intro i
  exact P.rank_le_last i _ (endpoints i).property

def Shared (live : Finset I) (endpoints : P.PrefixEnd) (i : I) (a : A) : Prop :=
  a ∈ P.support endpoints i ∧ ∃ j ∈ live, j ≠ i ∧ a ∈ P.support endpoints j

def IsFirst (live : Finset I) (endpoints : P.PrefixEnd) (i : I) (a : A) : Prop :=
  P.Shared live endpoints i a ∧
    ∀ b, P.Shared live endpoints i b → P.rank i a ≤ P.rank i b

def IsSecond (live : Finset I) (endpoints : P.PrefixEnd) (i : I) (a b : A) : Prop :=
  P.IsFirst live endpoints i a ∧ P.Shared live endpoints i b ∧ a ≠ b ∧
    ∀ c, P.Shared live endpoints i c → c ≠ a → P.rank i b ≤ P.rank i c

theorem shared_mono {oldLive newLive : Finset I} {old new : P.PrefixEnd}
    (hlive : newLive ⊆ oldLive) (hshort : P.Shortens old new)
    {i : I} {a : A} (h : P.Shared newLive new i a) :
    P.Shared oldLive old i a := by
  obtain ⟨hi,j,hj,hji,hja⟩ := h
  exact ⟨P.support_mono hshort i hi,j,hlive hj,hji,P.support_mono hshort j hja⟩

theorem shared_not_first_vertex (live : Finset I) (endpoints : P.PrefixEnd)
    (i : I) : ¬P.Shared live endpoints i (P.first i) := by
  rintro ⟨_,j,_,hji,hj⟩
  exact P.first_private i j (Ne.symm hji) (P.support_subset endpoints j hj)

theorem first_unique {live : Finset I} {endpoints : P.PrefixEnd}
    {i : I} {a b : A} (ha : P.IsFirst live endpoints i a)
    (hb : P.IsFirst live endpoints i b) : a = b := by
  apply P.rank_injective i (P.support_subset endpoints i ha.1.1)
    (P.support_subset endpoints i hb.1.1)
  exact le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

theorem first_survives {oldLive newLive : Finset I} {old new : P.PrefixEnd}
    (hlive : newLive ⊆ oldLive) (hshort : P.Shortens old new)
    {i : I} {a : A} (hfirst : P.IsFirst oldLive old i a)
    (hshared : P.Shared newLive new i a) : P.IsFirst newLive new i a := by
  refine ⟨hshared,?_⟩
  intro b hb
  exact hfirst.2 b (P.shared_mono hlive hshort hb)

theorem first_survives_with_witness {oldLive newLive : Finset I} {old new : P.PrefixEnd}
    (hlive : newLive ⊆ oldLive) (hshort : P.Shortens old new)
    {i j : I} {a : A} (hfirst : P.IsFirst oldLive old i a)
    (ha : a ∈ P.support new i) (hj : j ∈ newLive) (hji : j ≠ i)
    (haj : a ∈ P.support new j) : P.IsFirst newLive new i a :=
  P.first_survives hlive hshort hfirst ⟨ha,j,hj,hji,haj⟩

theorem second_rank_gt {live : Finset I} {endpoints : P.PrefixEnd}
    {i : I} {a b : A} (h : P.IsSecond live endpoints i a b) :
    P.rank i a < P.rank i b := by
  have hle := h.1.2 b h.2.1
  have hne : P.rank i a ≠ P.rank i b := by
    intro heq
    exact h.2.2.1 (P.rank_injective i
      (P.support_subset endpoints i h.1.1.1)
      (P.support_subset endpoints i h.2.1.1) heq)
  omega

/-- After shortening, the old second shared vertex becomes first if the
old first one is no longer shared and the second remains shared. -/
theorem second_becomes_first {oldLive newLive : Finset I} {old new : P.PrefixEnd}
    (hlive : newLive ⊆ oldLive) (hshort : P.Shortens old new)
    {i : I} {a b : A} (hsecond : P.IsSecond oldLive old i a b)
    (hgone : ¬P.Shared newLive new i a) (hshared : P.Shared newLive new i b) :
    P.IsFirst newLive new i b := by
  refine ⟨hshared,?_⟩
  intro c hc
  have hca : c ≠ a := by intro h; subst c; exact hgone hc
  exact hsecond.2.2.2 c (P.shared_mono hlive hshort hc) hca

theorem exists_first (live : Finset I) (endpoints : P.PrefixEnd) (i : I)
    (h : ∃ a, P.Shared live endpoints i a) :
    ∃ a, P.IsFirst live endpoints i a := by
  classical
  let shared := (P.support endpoints i).filter (P.Shared live endpoints i)
  have hne : shared.Nonempty := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,Finset.mem_filter.mpr ⟨ha.1,ha⟩⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image shared (P.rank i) hne
  refine ⟨a,(Finset.mem_filter.mp ha).2,?_⟩
  intro b hb
  exact hmin b (Finset.mem_filter.mpr ⟨hb.1,hb⟩)

theorem exists_second (live : Finset I) (endpoints : P.PrefixEnd) (i : I)
    {a : A} (hfirst : P.IsFirst live endpoints i a)
    (h : ∃ b, P.Shared live endpoints i b ∧ b ≠ a) :
    ∃ b, P.IsSecond live endpoints i a b := by
  classical
  let shared := (P.support endpoints i).filter fun b =>
    P.Shared live endpoints i b ∧ b ≠ a
  have hne : shared.Nonempty := by
    obtain ⟨b,hb,hba⟩ := h
    exact ⟨b,Finset.mem_filter.mpr ⟨hb.1,hb,hba⟩⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image shared (P.rank i) hne
  have hprop := (Finset.mem_filter.mp hb).2
  refine ⟨b,hfirst,hprop.1,Ne.symm hprop.2,?_⟩
  intro c hc hca
  exact hmin c (Finset.mem_filter.mpr ⟨hc.1,hc,hca⟩)

theorem shared_rank_pos {live : Finset I} {endpoints : P.PrefixEnd}
    {i : I} {a : A} (h : P.Shared live endpoints i a) : 0 < P.rank i a := by
  have hne : a ≠ P.first i := by
    rintro rfl
    exact P.shared_not_first_vertex live endpoints i h
  have hrank : P.rank i a ≠ 0 := by
    intro hrank
    apply hne
    exact P.rank_injective i (P.support_subset endpoints i h.1) (P.first_mem i)
      (hrank.trans (P.first_rank i).symm)
  omega

def cutOne (endpoints : P.PrefixEnd) (i : I) (a : A)
    (ha : a ∈ P.support endpoints i) : P.PrefixEnd :=
  Function.update endpoints i ⟨a,P.support_subset endpoints i ha⟩

@[simp] theorem cutOne_same (endpoints : P.PrefixEnd) (i : I) (a : A)
    (ha : a ∈ P.support endpoints i) :
    (P.cutOne endpoints i a ha i).val = a := by simp [cutOne]

theorem cutOne_ne (endpoints : P.PrefixEnd) (i : I) (a : A)
    (ha : a ∈ P.support endpoints i) {j : I} (hji : j ≠ i) :
    P.cutOne endpoints i a ha j = endpoints j := by simp [cutOne,hji]

theorem cutOne_shortens (endpoints : P.PrefixEnd) (i : I) (a : A)
    (ha : a ∈ P.support endpoints i) :
    P.Shortens endpoints (P.cutOne endpoints i a ha) := by
  intro j
  by_cases hji : j=i
  · subst j
    simpa only [cutOne_same] using ((P.mem_support endpoints i a).mp ha).2
  · rw [P.cutOne_ne endpoints i a ha hji]

theorem mem_cutOne_same (endpoints : P.PrefixEnd) (i : I) (a : A)
    (ha : a ∈ P.support endpoints i) (b : A) :
    b ∈ P.support (P.cutOne endpoints i a ha) i ↔
      b ∈ P.support endpoints i ∧ P.rank i b ≤ P.rank i a := by
  have hbound := ((P.mem_support endpoints i a).mp ha).2
  simp only [mem_support,cutOne_same]
  constructor
  · rintro ⟨hb,hba⟩
    exact ⟨⟨hb,hba.trans hbound⟩,hba⟩
  · rintro ⟨⟨hb,_⟩,hba⟩
    exact ⟨hb,hba⟩

/-- Cutting at a shared point keeps the old first shared point. -/
theorem first_mem_cutOne (live : Finset I) (endpoints : P.PrefixEnd)
    (i : I) (a : A) (ha : P.Shared live endpoints i a)
    {j : I} {b : A} (hb : P.IsFirst live endpoints j b) :
    b ∈ P.support (P.cutOne endpoints i a ha.1) j := by
  by_cases hji : j=i
  · subst j
    exact (P.mem_cutOne_same endpoints i a ha.1 b).mpr ⟨hb.1.1,hb.2 a ha⟩
  · have heq := P.cutOne_ne endpoints i a ha.1 hji
    simpa only [support,heq] using hb.1.1

/-- Shorten every currently live prefix meeting a designated vertex. -/
def cutAll (live : Finset I) (endpoints : P.PrefixEnd) (a : A) : P.PrefixEnd :=
  fun i => if h : i ∈ live ∧ a ∈ P.support endpoints i then
    ⟨a,P.support_subset endpoints i h.2⟩ else endpoints i

theorem cutAll_shortens (live : Finset I) (endpoints : P.PrefixEnd) (a : A) :
    P.Shortens endpoints (P.cutAll live endpoints a) := by
  intro i
  by_cases h : i ∈ live ∧ a ∈ P.support endpoints i
  · simp only [cutAll,dif_pos h]
    exact ((P.mem_support endpoints i a).mp h.2).2
  · simp only [cutAll,dif_neg h,le_refl]

theorem cutAll_of_mem (live : Finset I) (endpoints : P.PrefixEnd) (a : A)
    {i : I} (hi : i ∈ live) (ha : a ∈ P.support endpoints i) :
    (P.cutAll live endpoints a i).val = a := by
  simp [cutAll,hi,ha]

theorem cutAll_of_not_live (live : Finset I) (endpoints : P.PrefixEnd) (a : A)
    {i : I} (hi : i ∉ live) : P.cutAll live endpoints a i = endpoints i := by
  simp [cutAll,hi]

theorem cutAll_of_not_mem (live : Finset I) (endpoints : P.PrefixEnd) (a : A)
    {i : I} (ha : a ∉ P.support endpoints i) :
    P.cutAll live endpoints a i = endpoints i := by
  simp [cutAll,ha]

theorem cutAll_support_mem (live : Finset I) (endpoints : P.PrefixEnd) (a : A)
    {i : I} (hi : i ∈ live) (ha : a ∈ P.support endpoints i) (b : A) :
    b ∈ P.support (P.cutAll live endpoints a) i ↔
      b ∈ P.support endpoints i ∧ P.rank i b ≤ P.rank i a := by
  have hbound := ((P.mem_support endpoints i a).mp ha).2
  simp only [mem_support,P.cutAll_of_mem live endpoints a hi ha]
  constructor
  · rintro ⟨hb,hba⟩
    exact ⟨⟨hb,hba.trans hbound⟩,hba⟩
  · rintro ⟨⟨hb,_⟩,hba⟩
    exact ⟨hb,hba⟩

end System
end Congest.PrefixSystem
