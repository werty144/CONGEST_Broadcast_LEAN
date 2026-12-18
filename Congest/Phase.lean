import Congest.PathComparator
import Congest.Sampling

/-!
# Fixed incidence selection and the random colored comparator

The selected `r` incidences at each remaining non-source vertex are chosen
before coloring. This file relates the cardinality of the concrete graph
comparator to the exact finite probability calculation in `Sampling`.

Vertices outside the remaining set are uncolored. In particular they are
not accidentally made absorbing blue vertices by the formal representation.
-/

namespace Congest.Phase

open scoped BigOperators
open PathComparator

noncomputable section

variable {Vertex Remaining : Type*}
variable [Fintype Remaining] [DecidableEq Remaining]

def endpointVertex (source : Vertex) (embed : Remaining → Vertex) : Option Remaining → Vertex
  | none => source
  | some v => embed v

/-- An auxiliary Boolean color, used only to test selected endpoints.
Its default outside the remaining set does not define the absorbing set. -/
def extendedColor (embed : Remaining → Vertex) (color : Remaining → Bool) (v : Vertex) : Bool := by
  classical
  exact if h : ∃ u, embed u = v then color (Classical.choose h) else false

omit [DecidableEq Remaining] in
theorem extendedColor_embed (embed : Remaining → Vertex) (hinjective : Function.Injective embed)
    (color : Remaining → Bool) (v : Remaining) :
    extendedColor embed color (embed v) = color v := by
  classical
  have hv : ∃ u, embed u = embed v := ⟨v, rfl⟩
  simp only [extendedColor, dif_pos hv]
  exact congrArg color (hinjective (Classical.choose_spec hv))

omit [DecidableEq Remaining] in
theorem extendedColor_source (source : Vertex) (embed : Remaining → Vertex)
    (hsource : ∀ v, embed v ≠ source) (color : Remaining → Bool) :
    extendedColor embed color source = false := by
  classical
  have hh : ¬∃ v, embed v = source := by simpa using hsource
  simp [extendedColor, hh]

def red (embed : Remaining → Vertex) (color : Remaining → Bool) : Set Vertex :=
  {v | ∃ u, embed u = v ∧ color u = true}

def blue (source : Vertex) (embed : Remaining → Vertex) (color : Remaining → Bool) : Set Vertex :=
  {v | v = source ∨ ∃ u, embed u = v ∧ color u = false}

omit [Fintype Remaining] [DecidableEq Remaining] in
theorem red_blue_disjoint (source : Vertex) (embed : Remaining → Vertex)
    (hinjective : Function.Injective embed) (hsource : ∀ v, embed v ≠ source)
    (color : Remaining → Bool) : Disjoint (red embed color) (blue source embed color) := by
  rw [Set.disjoint_left]
  rintro v ⟨u, hu, hred⟩ (hs | ⟨w, hw, hblue⟩)
  · exact hsource u (hu.trans hs)
  · have heq : u = w := hinjective (hu.trans hw.symm)
    subst w
    rw [hred] at hblue
    cases hblue

def eligible (source : Vertex) (embed : Remaining → Vertex) {r : ℕ}
    (endpoint : Remaining × Fin r → Option Remaining) (color : Remaining → Bool)
    (i : Remaining × Fin r) : Prop :=
  PathComparator.Coloring.Eligible (extendedColor embed color)
    (fun j => embed j.1) (fun j => endpointVertex source embed (endpoint j)) i

instance eligibleDecidable (source : Vertex) (embed : Remaining → Vertex) {r : ℕ}
    (endpoint : Remaining × Fin r → Option Remaining) (color : Remaining → Bool) :
    DecidablePred (eligible source embed endpoint color) :=
  PathComparator.Coloring.eligibleDecidable _ _ _

def comparatorSize (source : Vertex) (embed : Remaining → Vertex) {r : ℕ}
    (endpoint : Remaining × Fin r → Option Remaining) (color : Remaining → Bool) : ℕ :=
  Fintype.card {i // eligible source embed endpoint color i}

omit [DecidableEq Remaining] in
/-- Exact equality between the size of the graph comparator and the
retained-incidence random variable used in Appendix A.4. -/
theorem comparatorSize_eq_retained (source : Vertex) (embed : Remaining → Vertex)
    (hinjective : Function.Injective embed) (hsource : ∀ v, embed v ≠ source) {r : ℕ}
    (endpoint : Remaining × Fin r → Option Remaining) (color : Remaining → Bool) :
    (comparatorSize source embed endpoint color : ℝ) =
      ∑ i : Remaining × Fin r, Sampling.Coloring.retained color i.1 (endpoint i) := by
  unfold comparatorSize eligible
  rw [PathComparator.Coloring.card_eligible_eq_indicators]
  apply Finset.sum_congr rfl
  intro i _
  rw [extendedColor_embed embed hinjective color i.1]
  cases he : endpoint i with
  | none => simp [endpointVertex, extendedColor_source source embed hsource, Sampling.Coloring.retained]
  | some v =>
      simp only [endpointVertex, extendedColor_embed embed hinjective color v,
        Sampling.Coloring.retained]
      cases color v <;> simp

theorem expected_comparatorSize (source : Vertex) (embed : Remaining → Vertex)
    (hinjective : Function.Injective embed) (hsource : ∀ v, embed v ≠ source)
    (r : ℕ) (endpoint : Remaining × Fin r → Option Remaining)
    (hdistinct : ∀ i v, endpoint i = some v → i.1 ≠ v) :
    (r : ℝ) * Fintype.card Remaining / 4 ≤
      (Sampling.Coloring.fair (V := Remaining)).expect
        (fun color => (comparatorSize source embed endpoint color : ℝ)) := by
  have hh := Sampling.Coloring.expected_comparator r endpoint hdistinct
  simpa only [comparatorSize_eq_retained source embed hinjective hsource] using hh

omit [DecidableEq Remaining] in
theorem eligible_origin_red (source : Vertex) (embed : Remaining → Vertex)
    (hinjective : Function.Injective embed) {r : ℕ}
    (endpoint : Remaining × Fin r → Option Remaining) (color : Remaining → Bool)
    (i : Remaining × Fin r) (hi : eligible source embed endpoint color i) :
    embed i.1 ∈ red embed color := by
  refine ⟨i.1, rfl, ?_⟩
  simpa only [extendedColor_embed embed hinjective] using hi.1

omit [DecidableEq Remaining] in
theorem eligible_target_blue (source : Vertex) (embed : Remaining → Vertex)
    (hinjective : Function.Injective embed) {r : ℕ}
    (endpoint : Remaining × Fin r → Option Remaining) (color : Remaining → Bool)
    (i : Remaining × Fin r) (hi : eligible source embed endpoint color i) :
    endpointVertex source embed (endpoint i) ∈ blue source embed color := by
  cases he : endpoint i with
  | none => exact Or.inl rfl
  | some v =>
      refine Or.inr ⟨v, rfl, ?_⟩
      have hh := hi.2
      simpa only [he, endpointVertex, extendedColor_embed embed hinjective] using hh

variable [Fintype Vertex] [DecidableEq Vertex] {G : SimpleGraph Vertex}

omit [Fintype Vertex] in
/-- Select the incidences once, before exposing any random color. For every
coloring they give an actual comparator, whose index type is exactly the
one counted by `comparatorSize`. The only packing premise is an ordinary
family of graph paths with the stated geometric properties. -/
theorem comparator_from_packing {Index : Type*} [Fintype Index]
    (source : Vertex) (embed : Remaining → Vertex) (hinjective : Function.Injective embed)
    (hsource : ∀ v, embed v ≠ source)
    (P : Family G Index) (r H C : ℕ)
    (hpath : ∀ i, (P.walk i).IsPath)
    (hlength : ∀ i, (P.walk i).length ≤ H)
    (hcongestion : ∀ e, P.congestion e ≤ C)
    (hmany : ∀ v, r ≤ P.incidentCount (embed v))
    (hdifferent : ∀ i, P.start i ≠ P.finish i)
    (hvertices : ∀ i, (P.start i = source ∨ ∃ v, embed v = P.start i) ∧
      (P.finish i = source ∨ ∃ v, embed v = P.finish i)) :
    ∃ endpoint : Remaining × Fin r → Option Remaining,
      (∀ i v, endpoint i = some v → i.1 ≠ v) ∧
      (∀ color : Remaining → Bool,
        ∃ Q : Family G {i // eligible source embed endpoint color i},
          (∀ i, Q.start i = embed i.val.1) ∧
          IsComparator Q (red embed color) (blue source embed color) r H C) ∧
      (r : ℝ) * Fintype.card Remaining / 4 ≤
        (Sampling.Coloring.fair (V := Remaining)).expect
          (fun color => (comparatorSize source embed endpoint color : ℝ)) := by
  classical
  obtain ⟨pick, target, hselected, hends, hdistinct⟩ :=
    PathComparator.exists_incidence_selection P embed r hmany hdifferent
  have htarget : ∀ i, ∃ e : Option Remaining, endpointVertex source embed e = target i := by
    intro i
    have hv : target i = source ∨ ∃ v, embed v = target i := by
      rcases hends i with ⟨_, ht⟩ | ⟨_, ht⟩
      · simpa only [ht] using (hvertices (pick i)).2
      · simpa only [ht] using (hvertices (pick i)).1
    rcases hv with hs | ⟨v, hv⟩
    · exact ⟨none, hs.symm⟩
    · exact ⟨some v, hv⟩
  choose endpoint hendpoint using htarget
  have hedistinct : ∀ i v, endpoint i = some v → i.1 ≠ v := by
    intro i v he hv
    apply hdistinct i
    have ht := hendpoint i
    simpa only [he, endpointVertex, hv] using ht
  refine ⟨endpoint, hedistinct, ?_,
    expected_comparatorSize source embed hinjective hsource r endpoint hedistinct⟩
  intro color
  apply PathComparator.Coloring.exists_comparator_with_uncolored P
    (fun i : Remaining × Fin r => embed i.1)
    (fun i => endpointVertex source embed (endpoint i)) pick (extendedColor embed color)
    (red embed color) (blue source embed color) r H C hpath hlength hcongestion
  · intro i
    simpa only [hendpoint i] using hends i
  · exact PathComparator.Coloring.local_injective_of_selected_copies embed hinjective r pick hselected
  · exact PathComparator.Coloring.incidence_count_le embed hinjective r
  · exact eligible_origin_red source embed hinjective endpoint color
  · exact eligible_target_blue source embed hinjective endpoint color

end

end Congest.Phase
