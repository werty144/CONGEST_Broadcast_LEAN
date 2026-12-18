import Congest.TerminalProjectionRoutes

/-! Assemble disjoint completed prefix components into one path family. -/
namespace Congest.TerminalProjection

open scoped BigOperators
open PathComparator
noncomputable section
universe u v
variable {V : Type v} [DecidableEq V] {G : SimpleGraph V}
variable {I : Type u} [Fintype I] [DecidableEq I] {source : V} {T : ℕ}
variable (L : LiftData G I source T) (state : L.system.State)

abbrev JointIndex := (c : state.components) × c.val.indices

/-- Disjoint completed supports give exactly one component for each
original prefix once the live set is empty. -/
def indexEquiv (hlive : state.live = ∅) : JointIndex L state ≃ I := by
  classical
  apply Equiv.ofBijective (fun q : JointIndex L state => q.2.val)
  constructor
  · rintro ⟨c,i⟩ ⟨d,j⟩ hxy
    change i.val = j.val at hxy
    have hc : c = d := by
      apply Subtype.ext
      by_contra hne
      have hsep := state.separated c.property d.property hne
      have hx : L.system.first i.val ∈ c.val.support L.system state.ends :=
        Finset.mem_biUnion.mpr ⟨i.val,i.property,L.system.first_mem_support state.ends i.val⟩
      have hy : L.system.first i.val ∈ d.val.support L.system state.ends := by
        rw [hxy]
        exact Finset.mem_biUnion.mpr
          ⟨j.val,j.property,L.system.first_mem_support state.ends j.val⟩
      exact Finset.disjoint_left.mp hsep hx hy
    subst d
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxy))
  · intro i
    have hcovered : i ∈ L.system.covered state.components := by
      rw [state.cover,hlive]
      simp
    obtain ⟨c,hc,hi⟩ := Finset.mem_biUnion.mp hcovered
    exact ⟨⟨⟨c,hc⟩,⟨i,hi⟩⟩,rfl⟩

@[simp] theorem indexEquiv_apply (hlive : state.live = ∅) (q : JointIndex L state) :
    indexEquiv L state hlive q = q.2.val := rfl

variable (routes : ∀ c ∈ state.components, ComponentRoutes L state.ends c)

include routes

def jointFamily : Family G (JointIndex L state) where
  start q := L.origin q.2.val
  finish q := (routes q.1.val q.1.property).finish q.2
  walk q := (routes q.1.val q.1.property).walk q.2

theorem joint_congestion (e : Sym2 V) :
    (jointFamily L state routes).congestion e ≤ 4 := by
  classical
  let term (c : state.components) : ℕ :=
    ∑ i : c.val.indices, if e ∈ ((routes c.val c.property).walk i).edges then 1 else 0
  have hsupport (c : state.components) (hp : 0 < term c) :
      Atom.edge e ∈ c.val.support L.system state.ends := by
    have hex : ∃ i : c.val.indices, e ∈ ((routes c.val c.property).walk i).edges := by
      by_contra hnone
      push_neg at hnone
      have hz : term c = 0 := by simp [term,hnone]
      omega
    obtain ⟨i,hi⟩ := hex
    exact (routes c.val c.property).support i e hi
  have huniq (c d : state.components) (hc : 0 < term c) (hd : 0 < term d) : c = d := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (state.separated c.property d.property hne)
      (hsupport c hc) (hsupport d hd)
  change (∑ q : JointIndex L state,
    if e ∈ ((routes q.1.val q.1.property).walk q.2).edges then 1 else 0) ≤ 4
  rw [Fintype.sum_sigma]
  change (∑ c : state.components, term c) ≤ 4
  by_cases hex : ∃ c, 0 < term c
  · obtain ⟨c,hc⟩ := hex
    calc
      (∑ d : state.components, term d) = term c := by
        apply Finset.sum_eq_single c
        · intro d _ hdc
          by_contra hz
          exact hdc (huniq d c (Nat.pos_of_ne_zero hz) hc)
        · simp
      _ ≤ 4 := (routes c.val c.property).congestion e
  · have hz : ∀ c, term c = 0 := by
      intro c
      by_contra hc
      exact hex ⟨c,Nat.pos_of_ne_zero hc⟩
    simp only [hz,Finset.sum_const_zero,Nat.zero_le]

/-- One simple path per input prefix, preserving every origin and all
component congestion bounds. -/
theorem assemble (hlive : state.live = ∅) :
    ∃ P : Family G I,
      (∀ i, P.start i = L.origin i) ∧
      (∀ i, P.finish i = source ∨ ∃ j, P.finish i = L.origin j) ∧
      (∀ i, P.start i ≠ P.finish i) ∧
      (∀ i, (P.walk i).IsPath) ∧
      (∀ i, (P.walk i).length ≤ 4*T) ∧
      (∀ e, P.congestion e ≤ 4) := by
  classical
  let equiv := indexEquiv L state hlive
  let F := jointFamily L state routes
  let P : Family G I :=
    { start := fun i => F.start (equiv.symm i)
      finish := fun i => F.finish (equiv.symm i)
      walk := fun i => (F.walk (equiv.symm i)).bypass }
  have hindex (i : I) : (equiv.symm i).2.val = i := equiv.apply_symm_apply i
  refine ⟨P,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact congrArg L.origin (hindex i)
  · intro i
    rcases (routes (equiv.symm i).1.val (equiv.symm i).1.property).destination (equiv.symm i).2 with hs | ⟨j,_,hj⟩
    · exact Or.inl hs
    · exact Or.inr ⟨j,hj⟩
  · intro i
    exact (routes (equiv.symm i).1.val (equiv.symm i).1.property).distinct (equiv.symm i).2
  · intro i
    exact (F.walk (equiv.symm i)).bypass_isPath
  · intro i
    exact (F.walk (equiv.symm i)).length_bypass_le.trans
      ((routes (equiv.symm i).1.val (equiv.symm i).1.property).length (equiv.symm i).2)
  · intro e
    apply (F.congestion_le_of_injective_selection P equiv.symm equiv.symm.injective
      (fun i _ he => (F.walk (equiv.symm i)).edges_bypass_subset he) e).trans
    exact joint_congestion L state routes e

/-- Reindex the assembled paths by a finite interval, preserving the exact
origin multiplicity needed for terminal packing. -/
theorem assemble_packing (hlive : state.live = ∅) (W : Finset V) (hsource : source ∈ W)
    (r : ℕ) (horigin : ∀ i, L.origin i ∈ W)
    (hcount : ∀ v ∈ W, v ≠ source → Fintype.card {i // L.origin i = v} = r) :
    ∃ M : ℕ, ∃ P : Family G (Fin M),
      (∀ i, (P.walk i).IsPath) ∧ (∀ i, (P.walk i).length ≤ 4*T) ∧
      (∀ e, P.congestion e ≤ 4) ∧
      (∀ v ∈ W, v ≠ source → r ≤ P.incidentCount v) ∧
      (∀ i, P.start i ≠ P.finish i) ∧
      (∀ i, P.start i ∈ W ∧ P.finish i ∈ W) := by
  classical
  obtain ⟨F,hs,hf,hdist,hpath,hlen,hcon⟩ := assemble L state routes hlive
  let equiv := Fintype.equivFin I
  let P : Family G (Fin (Fintype.card I)) :=
    { start := fun j => F.start (equiv.symm j)
      finish := fun j => F.finish (equiv.symm j)
      walk := fun j => F.walk (equiv.symm j) }
  have hmany (v : V) (hv : v ∈ W) (hne : v ≠ source) : r ≤ F.incidentCount v := by
    rw [← hcount v hv hne]
    simp only [Fintype.card_subtype,Finset.card_filter,Family.incidentCount]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : L.origin i = v
    · simp only [hi,if_true,hs i,true_or,le_refl]
    · simp only [hi,if_false,Nat.zero_le]
  refine ⟨Fintype.card I,P,?_,?_,?_,?_,?_,?_⟩
  · exact fun j => hpath (equiv.symm j)
  · exact fun j => hlen (equiv.symm j)
  · intro e
    exact (F.congestion_le_of_injective_selection P equiv.symm equiv.symm.injective
      (fun _ _ he => he) e).trans (hcon e)
  · intro v hv hne
    have heq : P.incidentCount v = F.incidentCount v := by
      exact equiv.symm.sum_comp (fun i => if F.start i = v ∨ F.finish i = v then (1 : ℕ) else 0)
    rw [heq]
    exact hmany v hv hne
  · exact fun j => hdist (equiv.symm j)
  · intro j
    constructor
    · rw [show P.start j = F.start (equiv.symm j) from rfl,hs]
      exact horigin _
    · rcases hf (equiv.symm j) with hroot | ⟨i,hi⟩
      · exact hroot.symm ▸ hsource
      · exact hi.symm ▸ horigin i

end
end Congest.TerminalProjection
