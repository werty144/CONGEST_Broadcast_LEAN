import Congest.ConcreteBFSExecution

/-! The activation wave selects exactly the canonical BFS parents. -/

namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
noncomputable section

universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj] (hG : G.Connected)
variable {bits k : ℕ} (ids : Id ↪ ℕ) (source : Id) (payload : Fin k → Packet bits)

include hG

theorem wave (time : ℕ) (v : Id) :
    (state G ids source payload time v).level =
      (if G.dist source v ≤ time then G.dist source v+1 else 0) ∧
    (state G ids source payload time v).parent =
      (if G.dist source v ≤ time then parentPort G source v else none) := by
  induction time generalizing v with
  | zero =>
      by_cases hv : v = source
      · subst v
        simp [state_zero,initial,inputAt,parentPort_source,SimpleGraph.dist_self]
      · have hd : ¬ G.dist source v ≤ 0 := by
          have := hG.pos_dist_of_ne (Ne.symm hv)
          omega
        simp [state_zero,initial,inputAt,hv,hd]
  | succ time ih =>
      have ihv := ih v
      by_cases hd : G.dist source v ≤ time
      · have hlevel : (state G ids source payload time v).level = G.dist source v+1 := by
          simpa only [hd,if_true] using ihv.1
        have hparent : (state G ids source payload time v).parent = parentPort G source v := by
          simpa only [hd,if_true] using ihv.2
        have hnext : G.dist source v ≤ time+1 := by omega
        simp only [state_level_step,state_parent_step,hlevel,hparent,activate,
          Nat.zero_lt_succ,if_true,hnext]
        simp
      · have hlevel : (state G ids source payload time v).level = 0 := by
          simpa only [hd,if_false] using ihv.1
        have hparent : (state G ids source payload time v).parent = none := by
          simpa only [hd,if_false] using ihv.2
        rw [state_level_step,state_parent_step,hlevel,hparent]
        simp only [activate,Nat.lt_irrefl,if_false]
        by_cases hnext : G.dist source v ≤ time+1
        · have heq : G.dist source v = time+1 := by omega
          have hselect : firstPort (fun p => decide (0 < (inbox G ids source payload time v p).level)) =
              parentPort G source v := by
            unfold parentPort
            congr 1
            funext p
            have hlocal := ih (neighbor G v p)
            have hmetric := dist_neighbor_le G hG source v p
            by_cases hn : G.dist source (neighbor G v p) ≤ time
            · have hdistance : G.dist source (neighbor G v p)+1 = G.dist source v := by omega
              simp [inbox,outgoing,hlocal.1,hn,hdistance]
              omega
            · have hdistance : ¬ G.dist source (neighbor G v p)+1 = G.dist source v := by omega
              simp [inbox,outgoing,hlocal.1,hn,hdistance]
          rw [hselect]
          have hv : v ≠ source := by
            intro hv
            subst v
            simp [SimpleGraph.dist_self] at heq
          cases hp : parentPort G source v with
          | none => exact False.elim (parentPort_ne_none G hG source v hv hp)
          | some p =>
              have hpdepth := parentPort_some_depth G source v hp
              have hneighbor : G.dist source (neighbor G v p) ≤ time := by omega
              have hin : (inbox G ids source payload time v p).level = G.dist source v := by
                simp only [inbox,outgoing,(ih (neighbor G v p)).1,hneighbor,if_true,hpdepth]
              simp only [hin,hnext,if_true,hp]
              simp
        · have hselect : firstPort (fun p => decide (0 < (inbox G ids source payload time v p).level)) = none := by
            apply (firstPort_none _).mpr
            intro p
            have hmetric := (dist_neighbor_le G hG source v p).2
            have hn : ¬ G.dist source (neighbor G v p) ≤ time := by omega
            simp [inbox,outgoing,(ih (neighbor G v p)).1,hn]
          simp only [hselect,hnext,if_false]
          simp

theorem active_iff (time : ℕ) (v : Id) :
    0 < (state G ids source payload time v).level ↔ G.dist source v ≤ time := by
  rw [(wave G hG ids source payload time v).1]
  split <;> simp_all

theorem parent_active (time : ℕ) (v : Id)
    (hv : 0 < (state G ids source payload time v).level) :
    (state G ids source payload time v).parent = parentPort G source v := by
  have hd := (active_iff G hG ids source payload time v).mp hv
  simpa only [hd,if_true] using (wave G hG ids source payload time v).2

theorem level_depth (time : ℕ) (v : Id)
    (hv : 0 < (state G ids source payload time v).level) :
    (state G ids source payload time v).level-1 = G.dist source v := by
  have hd := (active_iff G hG ids source payload time v).mp hv
  simp only [(wave G hG ids source payload time v).1,hd,if_true,Nat.add_sub_cancel]

theorem inbox_parent_iff (time : ℕ) (v : Id) (p : Fin (rawView G v).ports)
    (hp : 0 < (inbox G ids source payload time v p).level) :
    (inbox G ids source payload time v p).parent = 1 ↔
      neighbor G v p ∈ (tree G hG source).children v := by
  have hparent := parent_active G hG ids source payload time (neighbor G v p) hp
  simp only [inbox,outgoing,hparent,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  exact parentPort_back_iff G hG source v p

theorem level_bound (time : ℕ) (v : Id) :
    (state G ids source payload time v).level ≤ Fintype.card Id := by
  rw [(wave G hG ids source payload time v).1]
  have hb := GraphData.dist_le_card_pred G hG source v
  have hc : 0 < Fintype.card Id := Fintype.card_pos_iff.mpr ⟨source⟩
  split <;> omega

end
end Congest.ConcreteBFS
