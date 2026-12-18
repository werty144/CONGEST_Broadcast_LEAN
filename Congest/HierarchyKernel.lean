import Congest.PhaseKernel

/-!
# The concrete random hierarchy of remaining sets

The kernel in this file keeps the source and removes exactly the origins
selected by `PhaseKernel`. Its finite-state evolution is the marginal of the
hierarchy construction that stores the phase outcomes and installed routes.
Short-path packing is a structural premise, independent of all random choices.
-/

namespace Congest.HierarchyKernel

open scoped BigOperators
open Sampling

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]

abbrev State (source : Vertex) := {W : Finset Vertex // source ∈ W}
abbrev NonSource {source : Vertex} (W : State source) :=
  {v : Vertex // v ∈ W.val ∧ v ≠ source}

def remaining {source : Vertex} (W : State source) : ℕ := W.val.card - 1

theorem nonSource_card {source : Vertex} (W : State source) :
    Fintype.card (NonSource W) = remaining W := by
  let e : NonSource W ≃ {v // v ∈ W.val.erase source} :=
    { toFun := fun v => ⟨v.val, Finset.mem_erase.mpr ⟨v.property.2, v.property.1⟩⟩
      invFun := fun v => ⟨v.val, (Finset.mem_erase.mp v.property).2,
        (Finset.mem_erase.mp v.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem W.property]
  rfl

structure Setup (Vertex : Type*) [Fintype Vertex] where
  graph : SimpleGraph Vertex
  source : Vertex
  r : ℕ
  H : ℕ
  cap : ℕ
  vertices_ge_two : 2 ≤ Fintype.card Vertex
  r_pos : 1 ≤ r
  r_le_vertices : r ≤ Fintype.card Vertex
  H_pos : 0 < H
  neighbors : ∀ v : Vertex, ∃ u, graph.Adj v u
  cap_large : 64 * Real.log (2 * (Fintype.card Vertex : ℝ)) ≤ cap

namespace Setup

variable (cfg : Setup Vertex)

def phaseConfig (W : State cfg.source) : PhaseKernel.Config Vertex (NonSource W) where
  graph := cfg.graph
  source := cfg.source
  embed := Subtype.val
  embed_injective := Subtype.val_injective
  source_outside := fun o => o.property.2
  r := cfg.r
  H := cfg.H
  cap := cfg.cap
  vertices_ge_two := cfg.vertices_ge_two
  r_pos := cfg.r_pos
  r_le_vertices := cfg.r_le_vertices
  H_pos := cfg.H_pos
  neighbors := cfg.neighbors
  cap_large := cfg.cap_large

abbrev Outcome (W : State cfg.source) :=
  Σ color : NonSource W → Bool, (cfg.phaseConfig W).Trace color

def next (W : State cfg.source) (outcome : cfg.Outcome W) : State cfg.source :=
  ⟨(cfg.phaseConfig W).remainingVertices outcome.1 outcome.2,
    (cfg.phaseConfig W).source_mem_remainingVertices outcome.1 outcome.2⟩

theorem baseVertices_eq (W : State cfg.source) :
    (cfg.phaseConfig W).baseVertices = W.val := by
  ext v
  simp only [PhaseKernel.Config.baseVertices, Finset.mem_insert, Finset.mem_map,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, phaseConfig]
  constructor
  · rintro (rfl | ⟨o, rfl⟩)
    · exact W.property
    · exact o.property.1
  · intro hv
    by_cases hvs : v = cfg.source
    · exact Or.inl hvs
    · exact Or.inr ⟨⟨v, hv, hvs⟩, rfl⟩

theorem next_subset (W : State cfg.source) (outcome : cfg.Outcome W) :
    (cfg.next W outcome).val ⊆ W.val := by
  rw [← cfg.baseVertices_eq W]
  exact (cfg.phaseConfig W).remainingVertices_subset outcome.1 outcome.2

theorem remaining_next (W : State cfg.source) (outcome : cfg.Outcome W) :
    remaining (cfg.next W outcome) = Fintype.card (NonSource W) -
      (cfg.phaseConfig W).removed outcome.1 outcome.2 := by
  unfold remaining next
  rw [(cfg.phaseConfig W).remainingVertices_card]
  omega

def transition (W : State cfg.source) : Distribution (State cfg.source) :=
  (cfg.phaseConfig W).law.map (cfg.next W)

def kernel (_ : ℕ) (W : State cfg.source) : Distribution (State cfg.source) :=
  cfg.transition W

def initial : State cfg.source := ⟨Finset.univ, Finset.mem_univ _⟩

def law (T : ℕ) : Distribution (State cfg.source) :=
  (Distribution.pure cfg.initial).evolve cfg.kernel T

/-- A precise short-path packing premise. Copies have separate `Fin M`
indices; their endpoints belong to the present remaining set. -/
def HasPacking (W : State cfg.source) : Prop :=
  ∃ M : ℕ, ∃ P : PathComparator.Family cfg.graph (Fin M),
    (∀ i, (P.walk i).IsPath) ∧
    (∀ i, (P.walk i).length ≤ cfg.H) ∧
    (∀ e, P.congestion e ≤ 4) ∧
    (∀ v : NonSource W, cfg.r ≤ P.incidentCount v.val) ∧
    (∀ i, P.start i ≠ P.finish i) ∧
    (∀ i, P.start i ∈ W.val ∧ P.finish i ∈ W.val)

theorem transition_contraction (W : State cfg.source) (hpacking : cfg.HasPacking W) :
    (cfg.transition W).expect (fun w => (remaining w : ℝ)) ≤
      (31 / 32) * remaining W := by
  obtain ⟨M, P, hpath, hlength, hcongestion, hmany, hdifferent, hvertices⟩ := hpacking
  have hendpoint (v : Vertex) (hv : v ∈ W.val) :
      v = cfg.source ∨ ∃ w : NonSource W, w.val = v := by
    by_cases hvs : v = cfg.source
    · exact Or.inl hvs
    · exact Or.inr ⟨⟨v, hv, hvs⟩, rfl⟩
  have h := (cfg.phaseConfig W).contraction_from_packing P hpath hlength
    hcongestion hmany hdifferent
    (fun i => ⟨hendpoint _ (hvertices i).1, hendpoint _ (hvertices i).2⟩)
  rw [transition, Distribution.expect_map]
  simp only [cfg.remaining_next]
  simpa only [nonSource_card] using h

theorem remaining_eq_zero_iff {source : Vertex} (W : State source) :
    remaining W = 0 ↔ W.val = {source} := by
  have hpos : 0 < W.val.card := Finset.card_pos.mpr ⟨source, W.property⟩
  constructor
  · intro h
    have hc : W.val.card = 1 := by unfold remaining at h; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    have hs : source = v := by simpa only [hv, Finset.mem_singleton] using W.property
    simpa [hs] using hv
  · intro h
    simp [remaining, h]

/-- The actual evolving remaining-set law finishes within the paper's
logarithmic number of phases, given the structural packing theorem for every
remaining set. -/
theorem failure_probability (hpacking : ∀ W, cfg.HasPacking W) (α : ℝ) (T : ℕ)
    (hsteps : 32 * (α + 2) * Real.log (Fintype.card Vertex : ℝ) ≤ (T : ℝ)) :
    (cfg.law T).expect (fun W => if W.val ≠ {cfg.source} then 1 else 0) ≤
      (Fintype.card Vertex : ℝ) ^ (-(α + 1)) := by
  have hn : 0 < (Fintype.card Vertex : ℝ) := by
    have := cfg.vertices_ge_two
    exact_mod_cast (show 0 < Fintype.card Vertex by omega)
  have hinit : (Distribution.pure cfg.initial).expect
      (fun W => (remaining W : ℝ)) ≤ Fintype.card Vertex := by
    rw [Distribution.expect_pure]
    change ((Finset.univ.card - 1 : ℕ) : ℝ) ≤ Fintype.card Vertex
    exact_mod_cast (Nat.sub_le (Fintype.card Vertex) 1)
  have hstep (t : ℕ) (W : State cfg.source) :
      (cfg.kernel t W).expect (fun w => (remaining w : ℝ)) ≤
        (31 / 32) * remaining W := cfg.transition_contraction W (hpacking W)
  have h := (Distribution.pure cfg.initial).hierarchy_failure_bound cfg.kernel remaining
    (Fintype.card Vertex : ℝ) α T hn hinit hstep hsteps
  have heq (W : State cfg.source) :
      (if W.val ≠ {cfg.source} then (1 : ℝ) else 0) =
        (if 0 < remaining W then 1 else 0) := by
    have hiff : W.val ≠ {cfg.source} ↔ 0 < remaining W := by
      constructor
      · intro hne
        by_contra hnot
        exact hne ((remaining_eq_zero_iff W).mp (Nat.eq_zero_of_not_pos hnot))
      · intro hpos heq
        have hz := (remaining_eq_zero_iff W).mpr heq
        omega
    simp only [hiff]
  simpa only [law, funext heq] using h

end Setup
end
end Congest.HierarchyKernel
