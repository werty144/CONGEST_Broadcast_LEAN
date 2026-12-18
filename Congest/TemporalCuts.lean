import Congest.TemporalCutDefs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

namespace Congest.TemporalCuts

open scoped BigOperators
noncomputable section
universe u

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem values_nonempty (s t : V) (T : ℕ) (hne : s ≠ t) :
    (Values G s t T).Nonempty := by
  let a : V → ℕ := fun v => if v = s then 0 else T + 1
  refine ⟨capacity G a, a, ?_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [a]
    split_ifs <;> omega
  · simp [a]
  · simp [a, Ne.symm hne]

theorem cut_attained (s t : V) (T : ℕ) (hne : s ≠ t) :
    ∃ a : V → ℕ, Valid s t T a ∧ capacity G a = cut G s t T :=
  Nat.sInf_mem (values_nonempty G s t T hne)

theorem cut_le_capacity (s t : V) (T : ℕ) (a : V → ℕ)
    (ha : Valid s t T a) : cut G s t T ≤ capacity G a :=
  Nat.sInf_le ⟨a, ha, rfl⟩

theorem le_cut_iff (s t : V) (T k : ℕ) (hne : s ≠ t) :
    k ≤ cut G s t T ↔ ∀ a, Valid s t T a → k ≤ capacity G a := by
  constructor
  · intro h a ha
    exact h.trans (cut_le_capacity G s t T a ha)
  · intro h
    obtain ⟨a, ha, heq⟩ := cut_attained G s t T hne
    simpa only [heq] using h a ha

theorem edge_gap_cast (x y : ℕ) :
    ((Nat.dist x y - 1 : ℕ) : ℤ) = max (|(x : ℤ) - (y : ℤ)| - 1) 0 := by
  unfold Nat.dist
  by_cases h : (x : ℤ) ≤ (y : ℤ)
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

theorem integer_condition_of_le_cut (s t : V) (T k : ℕ)
    (hk : k ≤ cut G s t T) : IntegerCutCondition G s t T k := by
  intro a ha hs ht
  let b : V → ℕ := fun v => (a v).toNat
  have hb : Valid s t T b := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      dsimp [b]
      have hh := ha v
      omega
    · simp [b, hs]
    · simp [b, ht]
  have hnat := hk.trans (cut_le_capacity G s t T b hb)
  have hc : (capacity G b : ℤ) =
      ∑ e : UEdge G, max (|a e.val.1 - a e.val.2| - 1) 0 := by
    unfold capacity
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    rw [edge_gap_cast]
    simp only [b, Int.toNat_of_nonneg (ha _).1]
  exact hc ▸ (show (k : ℤ) ≤ (capacity G b : ℤ) by exact_mod_cast hnat)

/-- The two blocks share a boundary layer, but no transmission arc. -/
theorem edge_gap_split (x y h : ℕ) :
    Nat.dist x y - 1 =
      (Nat.dist (min x (h + 1)) (min y (h + 1)) - 1) +
      (Nat.dist (x - h) (y - h) - 1) := by
  unfold Nat.dist
  omega

theorem capacity_split (a : V → ℕ) (h : ℕ) :
    capacity G a = capacity G (fun v => min (a v) (h + 1)) +
      capacity G (fun v => a v - h) := by
  unfold capacity
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact edge_gap_split _ _ h

theorem cut_superadditive (s t : V) (A B : ℕ) (hne : s ≠ t) :
    cut G s t A + cut G s t B ≤ cut G s t (A + B) := by
  obtain ⟨a, ha, heq⟩ := cut_attained G s t (A + B) hne
  have hleft : Valid s t A (fun v => min (a v) (A + 1)) := by
    refine ⟨fun _ => Nat.min_le_right _ _, ?_, ?_⟩
    · simp [ha.2.1]
    · simp only [ha.2.2]
      omega
  have hright : Valid s t B (fun v => a v - A) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      dsimp
      have hv := ha.1 v
      omega
    · simp [ha.2.1]
    · simp only [ha.2.2]
      omega
  have h := Nat.add_le_add (cut_le_capacity G s t A _ hleft)
    (cut_le_capacity G s t B _ hright)
  rw [← capacity_split G a A, heq] at h
  exact h

theorem cut_dilate (s t : V) (T q : ℕ) (hne : s ≠ t) :
    q * cut G s t T ≤ cut G s t (q * T) := by
  induction q with
  | zero => simp
  | succ q ih =>
    simpa only [Nat.add_mul, Nat.one_mul] using
      (Nat.add_le_add_right ih (cut G s t T)).trans
        (cut_superadditive G s t (q * T) T hne)

theorem adjacent_gap_le_capacity (a : V → ℕ) {v w : V} (hvw : G.Adj v w) :
    Nat.dist (a v) (a w) - 1 ≤ capacity G a := by
  rcases lt_or_gt_of_ne (G.ne_of_adj hvw) with h | h
  · exact Finset.single_le_sum
      (f := fun e : UEdge G => Nat.dist (a e.val.1) (a e.val.2) - 1)
      (fun e _ => Nat.zero_le _)
      (Finset.mem_univ (⟨(v,w),hvw,h⟩ : UEdge G))
  · have hh := Finset.single_le_sum (s := Finset.univ)
      (f := fun e : UEdge G => Nat.dist (a e.val.1) (a e.val.2) - 1)
      (fun e _ => Nat.zero_le _)
      (Finset.mem_univ (⟨(w,v),G.symm hvw,h⟩ : UEdge G))
    simpa only [capacity, Nat.dist_comm] using hh

theorem walk_label_bound (a : V → ℕ) (K : ℕ)
    (hedges : ∀ v w, G.Adj v w → Nat.dist (a v) (a w) ≤ K)
    {v w : V} (walk : G.Walk v w) :
    Nat.dist (a v) (a w) ≤ walk.length * K := by
  induction walk with
  | nil => simp
  | @cons v w z hvw walk ih =>
    have htriangle := Nat.dist.triangle_inequality (a v) (a w) (a z)
    have hedge := hedges v w hvw
    simp only [SimpleGraph.Walk.length_cons]
    calc
      Nat.dist (a v) (a z) ≤ Nat.dist (a v) (a w) + Nat.dist (a w) (a z) := htriangle
      _ ≤ K + walk.length * K := Nat.add_le_add hedge ih
      _ = (walk.length + 1) * K := by simp [Nat.add_mul, Nat.add_comm]

theorem sufficient_horizon (hG : G.Connected) (s t : V) (k : ℕ) (hne : s ≠ t) :
    k ≤ cut G s t (Fintype.card V * k) := by
  apply (le_cut_iff G s t _ k hne).2
  intro a ha
  by_contra h
  have hc : capacity G a < k := Nat.lt_of_not_ge h
  have hedges : ∀ v w, G.Adj v w → Nat.dist (a v) (a w) ≤ k := by
    intro v w hvw
    have hh := adjacent_gap_le_capacity G a hvw
    omega
  obtain ⟨p, hp⟩ := hG.exists_isPath s t
  have hlen : p.length + 1 ≤ Fintype.card V := by
    have hh := Finset.card_le_univ p.support.toFinset
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hh
    exact hh
  have hbound := walk_label_bound G a k hedges p
  rw [ha.2.1, ha.2.2, Nat.dist_zero_left] at hbound
  have hlen' : p.length ≤ Fintype.card V := by omega
  have hh := Nat.mul_le_mul_right k hlen'
  omega

def GoodHorizon (s : V) (k T : ℕ) : Prop :=
  ∀ t, t ≠ s → k ≤ cut G s t T

noncomputable def tau (s : V) (k : ℕ) : ℕ :=
  sInf {T | GoodHorizon G s k T}

theorem good_horizon_exists (hG : G.Connected) (s : V) (k : ℕ) :
    ∃ T, GoodHorizon G s k T := by
  refine ⟨Fintype.card V * k, ?_⟩
  intro t ht
  exact sufficient_horizon G hG s t k (Ne.symm ht)

theorem tau_good (hG : G.Connected) (s : V) (k : ℕ) :
    GoodHorizon G s k (tau G s k) :=
  Nat.sInf_mem (good_horizon_exists G hG s k)

theorem tau_le (s : V) (k T : ℕ) (h : GoodHorizon G s k T) : tau G s k ≤ T :=
  Nat.sInf_le h

theorem cut_zero (s t : V) (hne : s ≠ t) : cut G s t 0 = 0 := by
  obtain ⟨a, ha, heq⟩ := cut_attained G s t 0 hne
  have hz : capacity G a = 0 := by
    unfold capacity
    apply Finset.sum_eq_zero
    intro e _
    have hx := ha.1 e.val.1
    have hy := ha.1 e.val.2
    unfold Nat.dist
    omega
  omega

theorem tau_pos (hG : G.Connected) (s : V) (k : ℕ) (hk : 0 < k)
    (hn : 2 ≤ Fintype.card V) : 0 < tau G s k := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  have hgood := tau_good G hG s k t ht
  have hz := cut_zero G s t (Ne.symm ht)
  by_contra h
  have hzero : tau G s k = 0 := by omega
  rw [hzero, hz] at hgood
  omega

end
end Congest.TemporalCuts
