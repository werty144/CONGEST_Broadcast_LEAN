import Congest.ResidualVendor.MinCostFlow
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! A finite minimum-cost circulation supplies an integral unit-flow and
an integer potential. All optimization results used below have their
complete proofs in `ResidualVendor`; no graph theorem is postulated. -/

namespace Congest.ShortSourcePaths

open scoped BigOperators
open Cslib.Algorithms.Lean.MaxFlow

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) (Q : ℤ)

/-- Splitting the return arc through a fresh vertex prevents parallel arcs. -/
def circulationNetwork : CostNetwork (Option V) ℤ where
  cap
    | some x, some y => if G.Adj x y then 1 else 0
    | none, some y => if y = s then Fintype.card V + 1 else 0
    | some x, none => if x = t then Fintype.card V + 1 else 0
    | none, none => 0
  cost
    | some _, some _ => 1
    | some _, none => -Q
    | _, _ => 0
  balance _ := 0

variable {G s t Q}

abbrev Circulation := (circulationNetwork G s t Q).Flow

namespace Circulation

variable (f : Circulation (G := G) (s := s) (t := t) (Q := Q))

def amount : ℕ := f none (some s)

def physical (x y : V) : ℕ := f (some x) (some y)

theorem physical_le (x y : V) :
    f.physical x y ≤ if G.Adj x y then 1 else 0 := f.le_cap _ _

theorem physical_le_one (x y : V) : f.physical x y ≤ 1 := by
  have h := f.physical_le x y
  split_ifs at h <;> omega

theorem physical_zero (x y : V) (h : ¬ G.Adj x y) : f.physical x y = 0 := by
  have hcap := f.physical_le x y
  simp [h] at hcap
  exact hcap

@[simp] theorem none_none : f none none = 0 := by
  exact Nat.eq_zero_of_le_zero (f.le_cap none none)

theorem none_some (x : V) :
    f none (some x) = if x = s then f.amount else 0 := by
  by_cases h : x = s
  · subst x; simp [amount]
  · have hc := f.le_cap none (some x)
    simp [circulationNetwork, h] at hc
    simp [h, hc]

theorem some_none_initial (x : V) :
    f (some x) none = if x = t then f (some t) none else 0 := by
  by_cases h : x = t
  · subst x; simp
  · have hc := f.le_cap (some x) none
    simp [circulationNetwork, h] at hc
    simp [h, hc]

theorem return_eq_amount : f (some t) none = f.amount := by
  have hout : (∑ x : V, (f none (some x) : ℤ)) = f.amount := by
    simp [f.none_some]
  have hin : (∑ x : V, (f (some x) none : ℤ)) = f (some t) none := by
    apply Finset.sum_eq_single t
    · intro x _ hxt
      have hz := f.some_none_initial x
      simp only [hxt, ite_false] at hz
      simp [hz]
    · simp
  have hc := f.balance_eq none
  simp only [Fintype.sum_option, f.none_none, Nat.cast_zero, zero_add] at hc
  rw [hout, hin] at hc
  change _ - _ = 0 at hc
  omega

theorem some_none (x : V) :
    f (some x) none = if x = t then f.amount else 0 := by
  rw [f.some_none_initial x, f.return_eq_amount]

theorem physical_balance (x : V) :
    (∑ y, (f.physical x y : ℤ)) - (∑ y, (f.physical y x : ℤ)) =
      (if x = s then (f.amount : ℤ) else 0) -
      (if x = t then (f.amount : ℤ) else 0) := by
  have hc := f.balance_eq (some x)
  simp only [Fintype.sum_option, f.none_some, f.some_none, Nat.cast_ite,
    Nat.cast_zero, circulationNetwork] at hc
  change _ + (∑ y, (f.physical x y : ℤ)) -
    (_ + (∑ y, (f.physical y x : ℤ))) = 0 at hc
  omega

theorem amount_le_card (hst : s ≠ t) : f.amount ≤ Fintype.card V := by
  have hb := f.physical_balance s
  simp only [ite_true, hst, ite_false] at hb
  have ho : ∑ y, f.physical s y ≤ Fintype.card V := by
    calc
      _ ≤ ∑ _y : V, 1 := Finset.sum_le_sum fun y _ => f.physical_le_one s y
      _ = _ := by simp
  have hin : 0 ≤ ∑ y, (f.physical y s : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have ho' : (∑ y, (f.physical s y : ℤ)) ≤ Fintype.card V := by
    exact_mod_cast ho
  omega

end Circulation

/-- The circulation certificate needed for the temporal-cut argument. -/
structure IntegralCertificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (s t : V) (Q : ℤ) where
  flow : V → V → ℕ
  amount : ℕ
  potential : V → ℤ
  cap : ∀ x y, flow x y ≤ if G.Adj x y then 1 else 0
  balance : ∀ x,
    (∑ y, (flow x y : ℤ)) - (∑ y, (flow y x : ℤ)) =
      (if x = s then (amount : ℤ) else 0) -
      (if x = t then (amount : ℤ) else 0)
  gap : Q ≤ potential t - potential s
  used : ∀ x y, 0 < flow x y → 1 ≤ potential y - potential x
  unused : ∀ x y, G.Adj x y → flow x y = 0 → potential y - potential x ≤ 1
  amount_gap : (amount : ℤ) * (potential t - potential s) = amount * Q

/-- Integral optimal flow and potentials exist for every finite graph. -/
theorem exists_integralCertificate (hst : s ≠ t) :
    Nonempty (IntegralCertificate G s t Q) := by
  let M := circulationNetwork G s t Q
  obtain ⟨f, π, _, hcs⟩ := CostNetwork.exists_isMinCost_of_feasible
    (M := M) ⟨CostNetwork.Flow.zero M (fun _ => rfl)⟩
  change Circulation (G := G) (s := s) (t := t) (Q := Q) at f
  have hbound : f.amount < Fintype.card V + 1 :=
    Nat.lt_succ_of_le (f.amount_le_card hst)
  have hfor0 := hcs.1 none (some s) (by simpa [M, circulationNetwork, Circulation.amount] using hbound)
  have hfor1 := hcs.1 (some t) none
    (by simpa [M, circulationNetwork, f.return_eq_amount] using hbound)
  have hgap : Q ≤ π (some t) - π (some s) := by
    simp only [M, circulationNetwork] at hfor0 hfor1
    omega
  have heq (ha : 0 < f.amount) : π (some t) - π (some s) = Q := by
    have hback0 := hcs.2 none (some s) ha
    have hback1 := hcs.2 (some t) none (by simpa [f.return_eq_amount] using ha)
    simp only [M, circulationNetwork] at hfor0 hfor1 hback0 hback1
    omega
  refine ⟨{
    flow := f.physical
    amount := f.amount
    potential := fun v => π (some v)
    cap := f.physical_le
    balance := f.physical_balance
    gap := hgap
    used := ?_
    unused := ?_
    amount_gap := ?_
  }⟩
  · intro x y hpos
    have hb := hcs.2 (some x) (some y) hpos
    simp only [M, circulationNetwork] at hb
    omega
  · intro x y hadj hz
    have hc : f (some x) (some y) < M.cap (some x) (some y) := by
      change f.physical x y < _
      simp [hz, M, circulationNetwork, hadj]
    have hf := hcs.1 (some x) (some y) hc
    simp only [M, circulationNetwork] at hf
    omega
  · by_cases ha : f.amount = 0
    · simp [ha]
    · rw [heq (Nat.pos_of_ne_zero ha)]

end Congest.ShortSourcePaths
