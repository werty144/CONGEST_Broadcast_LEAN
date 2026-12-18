import Congest.TerminalProjectionLift

/-! Realize the initial ordered-prefix instance from the proved source paths. -/
namespace Congest.TerminalProjection

open scoped BigOperators
open PathComparator
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {source : V} {k T : ℕ}

abbrev InputIndex (W : Finset V) (source : V) (r : ℕ) :=
  {v : V // v ∈ W ∧ v ≠ source} × Fin r

theorem input_origin_fiber (W : Finset V) (source : V) (r : ℕ)
    (v : V) (hv : v ∈ W) (hne : v ≠ source) :
    Fintype.card {i : InputIndex W source r // i.1.val = v} = r := by
  let equiv : {i : InputIndex W source r // i.1.val = v} ≃ Fin r :=
    { toFun := fun i => i.val.2
      invFun := fun j => ⟨(⟨v,hv,hne⟩,j),rfl⟩
      left_inv := by
        intro i
        apply Subtype.ext
        apply Prod.ext
        · exact Subtype.ext i.property.symm
        · rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_fin] using Fintype.card_congr equiv

/-- Two distinct members of a congestion-one family cannot share an edge. -/
theorem disjoint_of_congestion_one {J : Type*} [Fintype J] [DecidableEq J]
    (P : Family G J) (hcon : ∀ e, P.congestion e ≤ 1)
    {i j : J} (hij : i ≠ j) (e : Sym2 V)
    (hi : e ∈ (P.walk i).edges) (hj : e ∈ (P.walk j).edges) : False := by
  classical
  have hsub : ({i,j} : Finset J) ⊆ Finset.univ.filter (fun a => e ∈ (P.walk a).edges) := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp only [Finset.mem_filter,Finset.mem_univ,true_and] <;> assumption
  have hh := Finset.card_le_card hsub
  have hc := hcon e
  simp only [Family.congestion,← Finset.card_filter] at hc
  have hpair : ({i,j} : Finset J).card = 2 := by simp [hij]
  rw [hpair] at hh
  omega

/-- Reverse each terminal's source paths and give every copy a private
start atom. The number of copies over each non-source terminal is exact. -/
theorem exists_input_lift (hpaths : ReferenceReduction.SourcePaths G source k T)
    (W : Finset V) (_hsource : source ∈ W) :
    ∃ L : LiftData G (InputIndex W source (k ⌈/⌉ T)) source T,
      (∀ i, L.origin i ∈ W) ∧
      (∀ v ∈ W, v ≠ source → Fintype.card {i // L.origin i = v} = k ⌈/⌉ T) := by
  classical
  choose P hs hf hpath hlen hcon using
    (fun v : {v : V // v ∈ W ∧ v ≠ source} => hpaths v.val v.property.2)
  let origin : InputIndex W source (k ⌈/⌉ T) → V := fun i => i.1.val
  let walk : ∀ i : InputIndex W source (k ⌈/⌉ T), G.Walk (origin i) source := fun i =>
    ((P i.1).walk i.2).reverse.copy (hf i.1 i.2) (hs i.1 i.2)
  have horigin : ∀ i, origin i ≠ source := fun i => i.1.property.2
  have hlength : ∀ i, (walk i).length ≤ T := by
    intro i
    simpa only [walk,SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_reverse] using hlen i.1 i.2
  have hdisjoint : ∀ i j, i ≠ j → origin i = origin j → ∀ e,
      e ∈ (walk i).edges → e ∈ (walk j).edges → False := by
    intro i j hij ho e hi hj
    rcases i with ⟨v,a⟩
    rcases j with ⟨w,b⟩
    have hvw : v = w := Subtype.ext ho
    subst w
    have hab : a ≠ b := by
      intro h
      subst b
      exact hij rfl
    simp only [walk,SimpleGraph.Walk.edges_copy,SimpleGraph.Walk.edges_reverse,List.mem_reverse] at hi hj
    exact disjoint_of_congestion_one (P v) (hcon v) hab e hi hj
  refine ⟨RootWalks.lift origin walk horigin hlength hdisjoint,?_,?_⟩
  · exact fun i => i.1.property.1
  · intro v hv hne
    exact input_origin_fiber W source (k ⌈/⌉ T) v hv hne

end
end Congest.TerminalProjection
