import Congest.NodePhase
import Congest.ProbabilityRestriction

/-! Exact projections of the concrete per-node color and creation coins.
Unused node coordinates are integrated out, and local trial arrays give the
independent origin/trial law used in the paper's finite probability proof. -/

namespace Congest.NodePhaseProbability

open Sampling NetworkProgram NetworkProgram.Program NodePhase
open ProbabilityRestriction
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

universe u v
variable {Vertex : Type u} {Origin : Type v}
variable [Fintype Vertex] [DecidableEq Vertex] [Fintype Origin] [DecidableEq Origin]

/-- The independent color coin drawn at every physical vertex restricts to
exactly the fair law on the remaining origins. -/
theorem color_law (G : SimpleGraph Vertex) (state : Global G (Input Vertex))
    (embed : Origin → Vertex) (hinj : Function.Injective embed) :
    ((colorProgram Vertex).law G state).map (fun coins o => (coins (embed o)).down) =
      Coloring.fair (V := Origin) := by
  change (Distribution.independent (fun _ : Vertex => NodePhase.colorLaw)).map
    (fun coins o => (coins (embed o)).down) = _
  rw [independent_restrict_map _ embed hinj (fun _ => ULift.down)]
  simp only [NodePhase.colorLaw, lift_lower, Coloring.fair]

/-- General local birth law: r independent coins at each node, restricted to
an injected collection of designated origins. -/
theorem birth_law (r : ℕ) (μ : Vertex → Distribution Bool)
    (embed : Origin → Vertex) (hinj : Function.Injective embed) :
    (Distribution.independent (fun v : Vertex => Distribution.independent
      (fun _ : Fin r => (μ v).map (ULift.up : Bool → ULift.{u} Bool)))).map
        (fun coins (i : Origin × Fin r) => (coins (embed i.1) i.2).down) =
      Distribution.independent (fun i : Origin × Fin r => μ (embed i.1)) := by
  rw [independent_restrict_trials_map _ embed hinj (fun _ => ULift.down)]
  simp only [lift_lower]

def statusFrom (source : Vertex) (embed : Origin → Vertex) (v : Vertex) : Status Vertex where
  member := decide (v = source ∨ ∃ o, embed o = v)
  source := decide (v = source)

def colorsFrom (source : Vertex) (embed : Origin → Vertex) (color : Origin → Bool) (v : Vertex) :
    Colors Vertex where
  status := statusFrom source embed v
  red := decide (v ∈ Phase.red embed color)
  blue := decide (v ∈ Phase.blue source embed color)

theorem red_iff (embed : Origin → Vertex) (coins : Vertex → Bool) (v : Vertex) :
    v ∈ Phase.red embed (fun o => coins (embed o)) ↔ (∃ o, embed o = v) ∧ coins v = true := by
  constructor
  · rintro ⟨o, rfl, hc⟩; exact ⟨⟨o,rfl⟩,hc⟩
  · rintro ⟨⟨o,rfl⟩,hc⟩; exact ⟨o,rfl,hc⟩

theorem blue_iff (source : Vertex) (embed : Origin → Vertex) (coins : Vertex → Bool) (v : Vertex) :
    v ∈ Phase.blue source embed (fun o => coins (embed o)) ↔
      v = source ∨ ((∃ o, embed o = v) ∧ coins v = false) := by
  constructor
  · rintro (hs | ⟨o,rfl,hc⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨⟨o,rfl⟩,hc⟩
  · rintro (hs | ⟨⟨o,rfl⟩,hc⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨o,rfl,hc⟩

theorem recolor_red (source : Vertex) (embed : Origin → Vertex) (hsource : ∀ o, embed o ≠ source)
    (coins : Vertex → Bool) (v : Vertex) :
    (recolor (statusFrom source embed v) (coins v)).red =
      decide (v ∈ Phase.red embed (fun o => coins (embed o))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [recolor, statusFrom, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false, decide_eq_true_eq,
    decide_eq_false_iff_not, red_iff]
  constructor
  · rintro ⟨⟨hs | hm,hns⟩,hc⟩
    · exact False.elim (hns hs)
    · exact ⟨hm,hc⟩
  · rintro ⟨hm,hc⟩
    refine ⟨⟨Or.inr hm,?_⟩,hc⟩
    intro hs
    obtain ⟨o,ho⟩ := hm
    exact hsource o (ho.trans hs)

theorem recolor_blue (source : Vertex) (embed : Origin → Vertex) (coins : Vertex → Bool) (v : Vertex) :
    (recolor (statusFrom source embed v) (coins v)).blue =
      decide (v ∈ Phase.blue source embed (fun o => coins (embed o))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [recolor, statusFrom, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false,
    decide_eq_true_eq, blue_iff]
  tauto

theorem recolor_eq (source : Vertex) (embed : Origin → Vertex) (hsource : ∀ o, embed o ≠ source)
    (coins : Vertex → Bool) (v : Vertex) :
    recolor (statusFrom source embed v) (coins v) =
      colorsFrom source embed (fun o => coins (embed o)) v := by
  change Colors.mk (statusFrom source embed v)
    (recolor (statusFrom source embed v) (coins v)).red
    (recolor (statusFrom source embed v) (coins v)).blue = _
  rw [recolor_red source embed hsource, recolor_blue]
  rfl

theorem color_eval (G : SimpleGraph Vertex) (source : Vertex) (embed : Origin → Vertex)
    (hsource : ∀ o, embed o ≠ source) (coins : (colorProgram Vertex).Choices) :
    (colorProgram Vertex).eval G (statusFrom source embed) coins =
      colorsFrom source embed (fun o => (coins (embed o)).down) := by
  funext v
  exact recolor_eq source embed hsource (fun v => (coins v).down) v

theorem color_expect (G : SimpleGraph Vertex) (source : Vertex) (embed : Origin → Vertex)
    (hinj : Function.Injective embed) (hsource : ∀ o, embed o ≠ source)
    (f : Global G (Colored Vertex) → ℝ) :
    (colorProgram Vertex).expect G (statusFrom source embed) f =
      (Coloring.fair (V := Origin)).expect (fun color => f (colorsFrom source embed color)) := by
  unfold NetworkProgram.Program.expect
  simp_rw [color_eval G source embed hsource]
  have h := Distribution.expect_map ((colorProgram Vertex).law G (statusFrom source embed))
    (fun (coins : (colorProgram Vertex).Choices) o => (coins (embed o)).down)
    (fun color => f (colorsFrom source embed color))
  rw [color_law G _ embed hinj] at h
  exact h.symm

variable [LinearOrder Vertex]

/-- This is the actual `creationProgram` choice law, with its local flow
frames, rather than a separately postulated array of token randomness. -/
theorem creation_law (G : SimpleGraph Vertex) (n r : ℕ)
    (state : Global G (fun view => Colors Vertex × NodeFlow.State Vertex n view))
    (embed : Origin → Vertex) (hinj : Function.Injective embed) :
    ((creationProgram (Id := Vertex) n r).law G state).map
        (fun coins (i : Origin × Fin r) => (coins (embed i.1) i.2).down) =
      Distribution.independent (fun i : Origin × Fin r => (state (embed i.1)).2.creationLaw r) :=
  birth_law r (fun v => (state v).2.creationLaw r) embed hinj

/-- Exact joint law of the initial physical token positions from the actual
per-node creation program. The ignored coordinates belong to non-origins. -/
theorem creation_position_law (G : SimpleGraph Vertex) (n r : ℕ)
    (state : Global G (fun view => Colors Vertex × NodeFlow.State Vertex n view))
    (embed : Origin → Vertex) (hinj : Function.Injective embed) :
    ((creationProgram (Id := Vertex) n r).law G state).map
        (fun coins (i : Origin × Fin r) =>
          if (coins (embed i.1) i.2).down then some (embed i.1) else none) =
      Distribution.independent (fun i : Origin × Fin r =>
        ((state (embed i.1)).2.creationLaw r).map (fun b => if b then some (embed i.1) else none)) := by
  have h := LocalRandomness.map_map ((creationProgram (Id := Vertex) n r).law G state)
    (fun (coins : (creationProgram (Id := Vertex) n r).Choices) (i : Origin × Fin r) =>
      (coins (embed i.1) i.2).down)
    (fun (coins : Origin × Fin r → Bool) (i : Origin × Fin r) => if coins i then some (embed i.1) else none)
  rw [creation_law G n r state embed hinj] at h
  rw [LocalRandomness.independent_map
    (fun i : Origin × Fin r => (state (embed i.1)).2.creationLaw r)
    (fun i b => if b then some (embed i.1) else none)] at h
  exact h.symm

theorem born_own {r : ℕ} (view : View Vertex) (red : Bool)
    (coins : Fin r → ULift.{u} Bool) (j : Fin r) :
    token view.self j ∈ born view red coins ↔ red = true ∧ (coins j).down = true := by
  cases red <;> simp [born, token]

theorem born_origin {r : ℕ} (view : View Vertex) (red : Bool)
    (coins : Fin r → ULift.{u} Bool) (w : Vertex) (j : Fin r) :
    token w j ∈ born view red coins ↔ red = true ∧ w = view.self ∧ (coins j).down = true := by
  cases red <;> simp [born, token] <;> aesop

/-- After creation, the trial is resident at its source exactly when its
local coin succeeds and the node is red. It cannot appear at another node. -/
theorem creation_resident (G : SimpleGraph Vertex) (n r : ℕ)
    (state : Global G (fun view => Colors Vertex × NodeFlow.State Vertex n view))
    (coins : (creationProgram (Id := Vertex) n r).Choices) (v w : Vertex) (j : Fin r) :
    token w j ∈ (((creationProgram (Id := Vertex) n r).eval G state coins v).sample.walk.resident) ↔
      (state v).1.red = true ∧ w = v ∧ (coins v j).down = true :=
  born_origin (view G v) (state v).1.red (coins v) w j

end
end Congest.NodePhaseProbability
