import Congest.CodingCutRecord
import Congest.TemporalCuts

namespace Congest.CodingCut

open NetworkProgram NetworkProgram.Program
open scoped BigOperators
noncomputable section
universe u

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem crossing_card (a : V → ℕ) (time : ℕ) :
    Fintype.card (Crossing G a time) =
      ∑ e : TemporalCuts.DEdge G,
        if a e.val.1 ≤ time ∧ time + 1 < a e.val.2 then 1 else 0 := by
  simp only [Crossing, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

theorem crossing_edge_count (x y H : ℕ) (hy : y ≤ H + 1) :
    (∑ time ∈ Finset.range H, if x ≤ time ∧ time + 1 < y then 1 else 0) = y - 1 - x := by
  rw [Finset.sum_boole]
  have hset : (Finset.range H).filter (fun time => x ≤ time ∧ time + 1 < y) =
      Finset.Ico x (y - 1) := by
    ext time
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  simp only [Nat.cast_id]

theorem all_crossings (a : V → ℕ) (H : ℕ) (ha : ∀ v, a v ≤ H + 1) :
    (∑ time ∈ Finset.range H, Fintype.card (Crossing G a time)) =
      TemporalCuts.capacity G a := by
  simp_rw [crossing_card]
  rw [Finset.sum_comm]
  have hc : (∑ e : TemporalCuts.DEdge G,
      ∑ time ∈ Finset.range H,
        if a e.val.1 ≤ time ∧ time + 1 < a e.val.2 then 1 else 0) =
      ∑ e : TemporalCuts.DEdge G, (a e.val.2 - 1 - a e.val.1) := by
    apply Finset.sum_congr rfl
    intro e _
    exact crossing_edge_count _ _ _ (ha e.val.2)
  rw [hc, TemporalCuts.sum_directed G (fun x y => a y - 1 - a x)]
  unfold TemporalCuts.capacity
  apply Finset.sum_congr rfl
  intro e _
  unfold Nat.dist
  omega

theorem slots_sum {S T : View V → Type u} (code : Program V S T)
    (a : V → ℕ) (time : ℕ) :
    slots G code a time =
      ∑ i ∈ Finset.range code.rounds, Fintype.card (Crossing G a (time + i)) := by
  induction code generalizing time with
  | «local» update => simp [slots, rounds]
  | exchange Message bits encode round => simp [slots, rounds]
  | draw Coin finite random => simp [slots, rounds]
  | seq first second ihfirst ihsecond =>
    rw [slots, ihfirst, ihsecond, rounds, Finset.sum_range_add]
    simp only [Nat.add_assoc]

theorem slots_le_capacity {S T : View V → Type u} (code : Program V S T)
    (a : V → ℕ) (H : ℕ) (hrounds : code.rounds ≤ H)
    (ha : ∀ v, a v ≤ H + 1) :
    slots G code a 0 ≤ TemporalCuts.capacity G a := by
  rw [slots_sum]
  simp only [Nat.zero_add]
  rw [← all_crossings G a H ha]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrounds)
    (by intro i _ _; exact Nat.zero_le _)

end
end Congest.CodingCut
