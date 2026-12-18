import Congest.PrefixWitness

/-!
# Partial finite prefix decompositions

Finished components are full paths, stars, or cyclic groups of prefixes.
The state records both their disjointness and the endpoint invariant of
the still-live prefixes. Its natural measure admits a minimum.
-/

namespace Congest.PrefixSystem

universe u v

inductive Component (I : Type u) (A : Type v) where
  | single (i : I)
  | star (indices : Finset I) (head : A)
  | cycles (indices : Finset I) (mate : I → I) (join : I → A)

noncomputable instance {I : Type u} {A : Type v} : DecidableEq (Component I A) :=
  Classical.decEq _

namespace Component

variable {I : Type u} {A : Type v} [DecidableEq I] [DecidableEq A]

def indices : Component I A → Finset I
  | .single i => {i}
  | .star S _ => S
  | .cycles S _ _ => S

variable (P : System I A) (ends : P.PrefixEnd)

def support (component : Component I A) : Finset A :=
  component.indices.biUnion (P.support ends)

def boundary : Component I A → Finset A
  | .single i => {(ends i).val}
  | .star _ head => {head}
  | .cycles _ _ _ => ∅

def Valid : Component I A → Prop
  | .single i => (ends i).val = P.last i
  | .star S head =>
      2 ≤ S.card ∧
      (∀ i ∈ S, (ends i).val = head) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a,
        a ∈ P.support ends i → a ∈ P.support ends j → a = head)
  | .cycles S mate join =>
      S.Nonempty ∧ Set.BijOn mate (S : Set I) (S : Set I) ∧
      (∀ i ∈ S, mate i ≠ i) ∧
      (∀ i ∈ S, join i ∈ P.support ends i ∧ (ends (mate i)).val = join i ∧
        join i ≠ (ends i).val) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a,
        a ∈ P.support ends i → a ∈ P.support ends j →
        (j = mate i ∧ a = join i) ∨ (i = mate j ∧ a = join j))

theorem indices_nonempty {component : Component I A} (h : component.Valid P ends) :
    component.indices.Nonempty := by
  cases component with
  | single i => exact Finset.singleton_nonempty i
  | star S a =>
    change S.Nonempty
    apply Finset.card_pos.mp
    have hh : 2 ≤ S.card := h.1
    omega
  | cycles S mate join => exact h.1

theorem mem_support {component : Component I A} {a : A} :
    a ∈ component.support P ends ↔ ∃ i ∈ component.indices, a ∈ P.support ends i := by
  exact Finset.mem_biUnion

theorem boundary_subset_support {component : Component I A}
    (h : component.Valid P ends) :
    component.boundary P ends ⊆ component.support P ends := by
  intro a ha
  cases component with
  | single i =>
    have heq : a=(ends i).val := Finset.mem_singleton.mp ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_singleton_self _,heq ▸ P.endpoint_mem ends i⟩
  | star S head =>
    have heq : a=head := Finset.mem_singleton.mp ha
    obtain ⟨i,hi⟩ := indices_nonempty P ends h
    have hend := h.2.1 i hi
    exact Finset.mem_biUnion.mpr ⟨i,hi,(heq.trans hend.symm) ▸ P.endpoint_mem ends i⟩
  | cycles S mate join => exact False.elim (Finset.not_mem_empty _ ha)

theorem support_congr {old new : P.PrefixEnd} (component : Component I A)
    (h : ∀ i ∈ component.indices, new i = old i) :
    component.support P new = component.support P old := by
  unfold support
  apply Finset.biUnion_congr rfl
  intro i hi
  simp only [System.support,h i hi]

theorem boundary_congr {old new : P.PrefixEnd} (component : Component I A)
    (h : ∀ i ∈ component.indices, new i = old i) :
    component.boundary P new = component.boundary P old := by
  cases component with
  | single i => simp only [boundary,h i (Finset.mem_singleton_self i)]
  | star S a => rfl
  | cycles S mate join => rfl

theorem valid_congr {old new : P.PrefixEnd} (component : Component I A)
    (h : ∀ i ∈ component.indices, new i = old i) :
    component.Valid P old → component.Valid P new := by
  cases component with
  | single i =>
    simp only [Valid,h i (Finset.mem_singleton_self i)]
    exact id
  | star S head =>
    rintro ⟨hcard,hends,hmeet⟩
    refine ⟨hcard,?_,?_⟩
    · intro i hi
      simpa only [h i hi] using hends i hi
    · intro i hi j hj hne a hai haj
      apply hmeet i hi j hj hne a
      · simpa only [System.support,h i hi] using hai
      · simpa only [System.support,h j hj] using haj
  | cycles S mate join =>
    rintro ⟨hne,hbij,hfixed,hjoins,hmeet⟩
    refine ⟨hne,hbij,hfixed,?_,?_⟩
    · intro i hi
      have hm : mate i ∈ S := hbij.mapsTo hi
      simpa only [System.support,h i hi,h (mate i) hm] using hjoins i hi
    · intro i hi j hj hne a hai haj
      apply hmeet i hi j hj hne a
      · simpa only [System.support,h i hi] using hai
      · simpa only [System.support,h j hj] using haj

end Component

namespace System

variable {I : Type u} {A : Type v} [Fintype I] [DecidableEq I] [DecidableEq A]
variable (P : System I A)

def covered (_P : System I A) (components : Finset (Component I A)) : Finset I :=
  components.biUnion Component.indices

def boundaries (ends : P.PrefixEnd) (components : Finset (Component I A)) : Finset A :=
  components.biUnion (Component.boundary P ends)

def finishedSupport (ends : P.PrefixEnd) (components : Finset (Component I A)) : Finset A :=
  components.biUnion (Component.support P ends)

structure State where
  ends : P.PrefixEnd
  live : Finset I
  components : Finset (Component I A)
  cover : P.covered components = Finset.univ \ live
  valid : ∀ c ∈ components, c.Valid P ends
  separated : (components : Set (Component I A)).Pairwise fun c d =>
    Disjoint (c.support P ends) (d.support P ends)
  witnessed : P.Witnessed (P.boundaries ends components) live ends
  avoids : P.AvoidsFinished (P.finishedSupport ends components)
    (P.boundaries ends components) live ends

namespace State

def measure (state : P.State) : ℕ := state.live.card + P.lengthSum state.ends

def initial : P.State where
  ends := P.full
  live := Finset.univ
  components := ∅
  cover := by simp [covered]
  valid := by simp
  separated := by simp
  witnessed := P.full_witnessed _ _
  avoids := by
    intro i hi a ha hfin
    simp [finishedSupport] at hfin

theorem covered_iff (state : P.State) (i : I) :
    i ∈ P.covered state.components ↔ i ∉ state.live := by
  rw [state.cover]
  simp

theorem not_live_of_component (state : P.State) {c : Component I A}
    (hc : c ∈ state.components) {i : I} (hi : i ∈ c.indices) : i ∉ state.live :=
  (state.covered_iff P i).mp (Finset.mem_biUnion.mpr ⟨c,hc,hi⟩)

theorem exists_minimum : ∃ state : P.State, ∀ other : P.State,
    state.measure P ≤ other.measure P := by
  classical
  have hex : ∃ n : ℕ, ∃ state : P.State, state.measure P = n :=
    ⟨(initial P).measure P,initial P,rfl⟩
  obtain ⟨state,hstate⟩ := Nat.find_spec hex
  refine ⟨state,?_⟩
  intro other
  rw [hstate]
  exact Nat.find_min' hex ⟨other,rfl⟩

/-- Replacing the live prefixes while retaining every finished prefix. -/
def reconfigure (state : P.State) (new : P.PrefixEnd)
    (hshort : P.Shortens state.ends new)
    (hkeep : ∀ i ∉ state.live, new i = state.ends i)
    (hwitness : P.Witnessed (P.boundaries state.ends state.components) state.live new) :
    P.State := by
  have hcomp (c : Component I A) (hc : c ∈ state.components) :
      ∀ i ∈ c.indices, new i = state.ends i :=
    fun i hi => hkeep i (state.not_live_of_component P hc hi)
  have hbound : P.boundaries new state.components =
      P.boundaries state.ends state.components := by
    unfold boundaries
    apply Finset.biUnion_congr rfl
    intro c hc
    exact c.boundary_congr P (hcomp c hc)
  have hsupport : P.finishedSupport new state.components =
      P.finishedSupport state.ends state.components := by
    unfold finishedSupport
    apply Finset.biUnion_congr rfl
    intro c hc
    exact c.support_congr P (hcomp c hc)
  refine ⟨new,state.live,state.components,state.cover,?_,?_,?_,?_⟩
  · intro c hc
    exact c.valid_congr P (hcomp c hc) (state.valid c hc)
  · intro c hc d hd hne
    rw [c.support_congr P (hcomp c hc),d.support_congr P (hcomp d hd)]
    exact state.separated hc hd hne
  · simpa only [hbound] using hwitness
  · rw [hsupport,hbound]
    exact P.avoidsFinished_shortens state.avoids (Finset.Subset.refl _) hshort

/-- At a minimum, another prefix's first shared point cannot lie strictly
inside a live prefix. The corresponding truncation preserves all state
invariants and strictly lowers the natural measure. -/
theorem marker_not_internal (state : P.State)
    (hmin : ∀ other : P.State, state.measure P ≤ other.measure P)
    {i j : I} {a : A} (hi : i ∈ state.live) (hj : j ∈ state.live)
    (hji : j ≠ i) (ha : a ∈ P.support state.ends i)
    (hfirst : P.IsFirst state.live state.ends j a) :
    a = (state.ends i).val := by
  by_contra hne
  let new := P.cutOne state.ends i a ha
  have hkeep : ∀ l ∉ state.live, new l = state.ends l := by
    intro l hl
    apply P.cutOne_ne state.ends i a ha
    intro heq
    subst l
    exact hl hi
  let other := state.reconfigure P new (P.cutOne_shortens state.ends i a ha) hkeep
    (P.cutOne_witnessed _ _ _ state.witnessed hi hj hji ha hfirst)
  have hlt : other.measure P < state.measure P :=
    Nat.add_lt_add_left (P.cutOne_lengthSum_lt state.ends i a ha hne) state.live.card
  exact (not_lt_of_ge (hmin other)) hlt

end State
end System
end Congest.PrefixSystem
