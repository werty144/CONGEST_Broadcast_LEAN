import Congest.TokenExtension
import Congest.RouteExecution

/-! Extending a concrete route family by inactive token identifiers. -/

namespace Congest.ExtendedRoutes

open Finset
noncomputable section

variable {I J V : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype V] [DecidableEq V]

def length (embed : I → J) (len : I → ℕ) : J → ℕ :=
  Function.extend embed len (fun _ => 0)

def position (embed : I → J) (pos : I → ℕ → V) (default : V) : J → ℕ → V :=
  Function.extend embed pos (fun _ _ => default)

@[simp] theorem length_embed (embed : I → J) (hinj : Function.Injective embed)
    (len : I → ℕ) (i : I) : length embed len (embed i) = len i :=
  hinj.extend_apply len (fun _ => 0) i

@[simp] theorem position_embed (embed : I → J) (hinj : Function.Injective embed)
    (pos : I → ℕ → V) (default : V) (i : I) : position embed pos default (embed i) = pos i :=
  hinj.extend_apply pos (fun _ _ => default) i

variable (embed : I → J) (hinj : Function.Injective embed)
  (active : Finset I) (len : I → ℕ) (pos : I → ℕ → V) (default : V)
include hinj

theorem tape_eq :
    RouteExecution.tape (active.image embed) (length embed len) (position embed pos default) =
      TokenExtension.extendTape embed (RouteExecution.tape active len pos) := by
  symm
  apply TokenExtension.extendTape_eq embed hinj
  · intro t i
    simp [RouteExecution.tape,hinj.mem_finset_image,length_embed,position_embed,hinj]
  · intro t j hj
    have hj' : j ∉ active.image embed := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact hj ⟨i,hi⟩
    simp [RouteExecution.tape,hj']

theorem start_eq :
    RouteExecution.start (active.image embed) (position embed pos default) =
      TokenExtension.extendStart embed (RouteExecution.start active pos) := by
  symm
  apply TokenExtension.extendStart_eq embed hinj
  · intro i
    simp [RouteExecution.start,hinj.mem_finset_image,position_embed,hinj]
  · intro j hj
    have hj' : j ∉ active.image embed := by
      intro h
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      exact hj ⟨i,hi⟩
    simp [RouteExecution.start,hj']

theorem edgeUsers_image (e : Sym2 V) :
    RouteExecution.edgeUsers (active.image embed) (length embed len)
      (position embed pos default) e = (RouteExecution.edgeUsers active len pos e).image embed := by
  ext j
  simp only [RouteExecution.edgeUsers,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,t,ht,he⟩
    rw [length_embed embed hinj] at ht
    rw [position_embed embed hinj] at he
    exact ⟨i,⟨hi,t,ht,he⟩,rfl⟩
  · rintro ⟨i,⟨hi,t,ht,he⟩,rfl⟩
    refine ⟨⟨i,hi,rfl⟩,t,?_,?_⟩
    · simpa only [length_embed embed hinj] using ht
    · simpa only [position_embed embed hinj] using he

theorem edgeUsers_bound (B : ℕ)
    (hbound : ∀ e, (RouteExecution.edgeUsers active len pos e).card ≤ B) :
    ∀ e, (RouteExecution.edgeUsers (active.image embed) (length embed len)
      (position embed pos default) e).card ≤ B := by
  intro e
  rw [edgeUsers_image embed hinj]
  exact (card_image_le).trans (hbound e)

end
end Congest.ExtendedRoutes
