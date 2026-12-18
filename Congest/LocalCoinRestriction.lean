import Congest.LocalTokenRandom
import Congest.ProbabilityRestriction

/-!
# Only resident-token coins are sampled operationally

The complete token-indexed array is a convenient finite probability space.
Its unused coordinates are unobservable: exactly the same local output law
is obtained by sampling the finite set already in this node's memory.
-/

namespace Congest.LocalTokenRandom

open Sampling NetworkProgram Finset

universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

theorem choose_local (view : View Id) (memory : Memory Id Token)
    (left right : Token → Option Id)
    (hcoins : ∀ i ∈ memory.walk.resident, left i = right i) :
    choose.update view memory left = choose.update view memory right := by
  have hdead : memory.walk.resident.filter (fun i => left i = none) =
      memory.walk.resident.filter (fun i => right i = none) := by
    apply filter_congr
    intro i hi
    rw [hcoins i hi]
  have hchosen : (fun i => if i ∈ memory.walk.resident then
      if memory.blue || decide (i ∈ memory.stopped) then none else left i else none) =
      (fun i => if i ∈ memory.walk.resident then
      if memory.blue || decide (i ∈ memory.stopped) then none else right i else none) := by
    funext i
    by_cases hi : i ∈ memory.walk.resident
    · simp only [if_pos hi,hcoins i hi]
    · simp only [if_neg hi]
  simp only [choose,hdead,hchosen]

def extendResident (memory : Memory Id Token)
    (coins : {i // i ∈ memory.walk.resident} → Option Id) : Token → Option Id :=
  fun i => if hi : i ∈ memory.walk.resident then coins ⟨i,hi⟩ else none

noncomputable section

/-- Equality for every observable of the entire new local memory, not just
for token destinations. Thus no enumeration of other nodes' identifiers is
needed to implement the mathematical draw instruction. -/
theorem choose_resident_expect (view : View Id) (memory : Memory Id Token)
    (f : Memory Id Token → ℝ) :
    (choose.law view memory).expect (fun coins => f (choose.update view memory coins)) =
      (Distribution.independent (fun _ : {i // i ∈ memory.walk.resident} => memory.policy)).expect
        (fun coins => f (choose.update view memory (extendResident memory coins))) := by
  have hrestrict := ProbabilityRestriction.independent_restrict
    (fun _ : Token => memory.policy) (Subtype.val : {i // i ∈ memory.walk.resident} → Token)
    Subtype.val_injective
  have hsame (coins : Token → Option Id) :
      choose.update view memory coins =
        choose.update view memory (extendResident memory (fun i => coins i.val)) := by
    apply choose_local
    intro i hi
    simp [extendResident,hi]
  have h := Distribution.expect_map (Distribution.independent (fun _ : Token => memory.policy))
    (fun (coins : Token → Option Id) (i : {i // i ∈ memory.walk.resident}) => coins i.val)
    (fun coins => f (choose.update view memory (extendResident memory coins)))
  rw [hrestrict] at h
  calc
    _ = (Distribution.independent (fun _ : Token => memory.policy)).expect
        (fun coins => f (choose.update view memory
          (extendResident memory (fun i => coins i.val)))) := by
      apply congrArg ((Distribution.independent (fun _ : Token => memory.policy)).expect)
      funext coins
      exact congrArg f (hsame coins)
    _ = _ := h.symm

end
end Congest.LocalTokenRandom
