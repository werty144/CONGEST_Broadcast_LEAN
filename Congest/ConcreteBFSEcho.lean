import Congest.ConcreteBFSWave

/-! Safety and completion time of the concrete echo convergecast. -/
namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
open scoped BigOperators
noncomputable section
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj] (hG : G.Connected)
variable {bits k : ℕ} (ids : Id ↪ ℕ) (source : Id) (payload : Fin k → Packet bits)

include hG

theorem echo_ready_value (time : ℕ) (v : Id)
    (hready : echoReady (state G ids source payload (time+1) v).level
      (inbox G ids source payload time v))
    (ih : ∀ w, 0 < (state G ids source payload time w).count →
      (state G ids source payload time w).count = (tree G hG source).count w ∧
      (state G ids source payload time w).maximum = (tree G hG source).maximum w) :
    (1 + ∑ p, if (inbox G ids source payload time v p).parent = 1 then
        (inbox G ids source payload time v p).count else 0,
      max ((state G ids source payload (time+1) v).level-1)
        (Finset.univ.sup (fun p => if (inbox G ids source payload time v p).parent = 1 then
          (inbox G ids source payload time v p).maximum else 0))) =
      ((tree G hG source).count v,(tree G hG source).maximum v) := by
  have hfields : ∀ p : Fin (rawView G v).ports,
      (if (inbox G ids source payload time v p).parent = 1 then
        (inbox G ids source payload time v p).count else 0) =
      (if parentPort G source (neighbor G v p) = some (backPort G v p) then
        (tree G hG source).count (neighbor G v p) else 0) ∧
      (if (inbox G ids source payload time v p).parent = 1 then
        (inbox G ids source payload time v p).maximum else 0) =
      (if parentPort G source (neighbor G v p) = some (backPort G v p) then
        (tree G hG source).maximum (neighbor G v p) else 0) := by
    intro p
    have hf := (inbox_parent_iff G hG ids source payload time v p (hready.2 p).1).trans
      (parentPort_back_iff G hG source v p).symm
    by_cases hp : (inbox G ids source payload time v p).parent = 1
    · have hc := hf.mp hp
      simp only [hp,hc,if_true]
      exact ih (neighbor G v p) ((hready.2 p).2 hp)
    · have hc := mt hf.mpr hp
      simp only [hp,hc,if_false,and_self]
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => (hfields p).1)
  have hm := Finset.sup_congr (s₁:=Finset.univ) rfl (fun p _ => (hfields p).2)
  rw [hs,hm,sum_child_ports,sup_child_ports]
  rw [level_depth G hG ids source payload (time+1) v hready.1]
  rw [RootedTree.count_eq,RootedTree.maximum_eq]
  rfl

theorem echo_correct (time : ℕ) (v : Id)
    (hc : 0 < (state G ids source payload time v).count) :
    (state G ids source payload time v).count = (tree G hG source).count v ∧
    (state G ids source payload time v).maximum = (tree G hG source).maximum v := by
  induction time generalizing v with
  | zero => exact False.elim (Nat.lt_irrefl 0 hc)
  | succ time ih =>
      by_cases hold : 0 < (state G ids source payload time v).count
      · obtain ⟨hcount,hmax⟩ := echo_persists G ids source payload time v hold
        exact ⟨hcount.trans (ih v hold).1,hmax.trans (ih v hold).2⟩
      · have hh := state_echo_step G ids source payload time v
        simp only [echo,hold,if_false] at hh
        by_cases hr : echoReady (state G ids source payload (time+1) v).level
            (inbox G ids source payload time v)
        · rw [if_pos hr] at hh
          exact Prod.mk.inj (hh.trans (echo_ready_value G hG ids source payload time v hr ih))
        · rw [if_neg hr] at hh
          have hz := (Prod.mk.inj hh).1
          omega

omit hG in
theorem count_zero_maximum_zero (time : ℕ) (v : Id)
    (hc : (state G ids source payload time v).count = 0) :
    (state G ids source payload time v).maximum = 0 := by
  induction time with
  | zero => rfl
  | succ time ih =>
      have hh := state_echo_step G ids source payload time v
      unfold echo at hh
      split_ifs at hh with hold hr
      · have hcount := (Prod.mk.inj hh).1
        omega
      · have hcount := (Prod.mk.inj hh).1
        omega
      · exact (Prod.mk.inj hh).2

omit hG in
theorem echo_positive_of_ready (time : ℕ) (v : Id)
    (hr : echoReady (state G ids source payload (time+1) v).level
      (inbox G ids source payload time v)) :
    0 < (state G ids source payload (time+1) v).count := by
  have hh := congrArg Prod.fst (state_echo_step G ids source payload time v)
  simp only [echo,hr,if_true] at hh
  split_ifs at hh with hold
  · simpa only [hh] using hold
  · simp only [Prod.fst] at hh
    omega

theorem echo_deadline (v : Id) :
    0 < (state G ids source payload
      (2*GraphData.radius G source+2-G.dist source v) v).count := by
  induction hrank : GraphData.radius G source-G.dist source v using Nat.strong_induction_on
      generalizing v with
  | h rank ih =>
      let time := 2*GraphData.radius G source+1-G.dist source v
      have hvbound := GraphData.dist_le_radius G source v
      have htime : time+1 = 2*GraphData.radius G source+2-G.dist source v := by
        dsimp [time]
        omega
      rw [← htime]
      apply echo_positive_of_ready
      constructor
      · apply (active_iff G hG ids source payload (time+1) v).mpr
        dsimp [time]
        omega
      · intro p
        have hpbound := GraphData.dist_le_radius G source (neighbor G v p)
        have hmetric := dist_neighbor_le G hG source v p
        have hpactive : 0 < (inbox G ids source payload time v p).level := by
          apply (active_iff G hG ids source payload time (neighbor G v p)).mpr
          dsimp [time]
          omega
        refine ⟨hpactive,?_⟩
        intro hp
        have hchild := (inbox_parent_iff G hG ids source payload time v p hpactive).mp hp
        have hd := (tree G hG source).child_depth hchild
        change G.dist source (neighbor G v p) = G.dist source v+1 at hd
        have hr := (tree G hG source).child_rank hchild
        change GraphData.radius G source-G.dist source (neighbor G v p) <
          GraphData.radius G source-G.dist source v at hr
        have hc := ih (GraphData.radius G source-G.dist source (neighbor G v p))
          (by omega) (neighbor G v p) rfl
        have ht : 2*GraphData.radius G source+2-G.dist source (neighbor G v p) = time := by
          dsimp [time]
          omega
        simpa only [ht] using hc

theorem count_bound (time : ℕ) (v : Id) :
    (state G ids source payload time v).count ≤ Fintype.card Id := by
  by_cases hc : 0 < (state G ids source payload time v).count
  · rw [(echo_correct G hG ids source payload time v hc).1]
    exact (tree G hG source).count_le_card v
  · omega

theorem maximum_bound (time : ℕ) (v : Id) :
    (state G ids source payload time v).maximum ≤ GraphData.radius G source := by
  by_cases hc : 0 < (state G ids source payload time v).count
  · rw [(echo_correct G hG ids source payload time v hc).2]
    exact (tree G hG source).maximum_le_radius v
  · rw [count_zero_maximum_zero G ids source payload time v (by omega)]
    exact Nat.zero_le _

end
end Congest.ConcreteBFS
