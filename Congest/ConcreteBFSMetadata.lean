import Congest.ConcreteBFSEcho

/-! Metadata agreement and dissemination before the common stopping time. -/
namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
noncomputable section
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj] (hG : G.Connected)
variable {bits k : ℕ} (ids : Id ↪ ℕ) (source : Id) (payload : Fin k → Packet bits)

theorem rawView_ports (v : Id) (k : ℕ) :
    (rawView G v).ports = (canonicalShared G v k).degree := by
  dsimp only [rawView,view,canonicalShared,SimpleGraph.degree]
  congr 1
  ext w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]

include hG

theorem metadata_cases (time : ℕ) (v : Id) :
    (state G ids source payload time v).metadata = emptyShared ∨
    (state G ids source payload time v).metadata = canonicalShared G source k := by
  induction time generalizing v with
  | zero => exact Or.inl rfl
  | succ time ih =>
      by_cases hn : 0 < (state G ids source payload time v).metadata.n
      · rw [metadata_persists G ids source payload time v hn]
        exact ih v
      · rw [state_metadata_step]
        simp only [discover,hn,if_false]
        by_cases hv : v = source
        · subst v
          simp only [state_input,inputAt,if_pos rfl,Option.isSome_some,if_true]
          by_cases hc : 0 < (state G ids source payload (time+1) source).count
          · rw [if_pos hc]
            right
            have he := echo_correct G hG ids source payload (time+1) source hc
            have hcount := (tree G hG source).count_root
            have hmax := (tree G hG source).maximum_root rfl
            change (tree G hG source).count source = Fintype.card Id at hcount
            change (tree G hG source).maximum source = GraphData.radius G source at hmax
            simp only [he.1,he.2,hcount,hmax,Option.getD_some,List.length_ofFn]
            rw [rawView_ports G source k]
            rfl
          · simp only [hc,if_false,true_or]
        · simp only [state_input,inputAt,hv,if_false,Option.isSome_none,Bool.false_eq_true]
          cases hp : (state G ids source payload (time+1) v).parent with
          | none => exact Or.inl rfl
          | some p => exact ih (neighbor G v p)

theorem metadata_correct (time : ℕ) (v : Id)
    (hn : 0 < (state G ids source payload time v).metadata.n) :
    (state G ids source payload time v).metadata = canonicalShared G source k := by
  rcases metadata_cases G hG ids source payload time v with hz | hc
  · rw [hz] at hn
    exact False.elim (Nat.lt_irrefl 0 hn)
  · exact hc

omit hG in
theorem source_metadata_of_count (time : ℕ)
    (hc : 0 < (state G ids source payload time source).count) :
    0 < (state G ids source payload time source).metadata.n := by
  cases time with
  | zero => exact False.elim (Nat.lt_irrefl 0 hc)
  | succ time =>
      by_cases hn : 0 < (state G ids source payload time source).metadata.n
      · rw [metadata_persists G ids source payload time source hn]
        exact hn
      · rw [state_metadata_step]
        simp only [discover,hn,if_false,state_input,inputAt,if_pos rfl,
          Option.isSome_some,if_true,hc]

theorem source_metadata_deadline :
    0 < (state G ids source payload (2*GraphData.radius G source+2) source).metadata.n := by
  apply source_metadata_of_count
  simpa only [SimpleGraph.dist_self,Nat.sub_zero] using echo_deadline G hG ids source payload source

theorem metadata_deadline (v : Id) :
    0 < (state G ids source payload
      (2*GraphData.radius G source+2+G.dist source v) v).metadata.n := by
  apply (tree G hG source).induction_depth
    (fun v => 0 < (state G ids source payload
      (2*GraphData.radius G source+2+G.dist source v) v).metadata.n)
  · simpa only [tree,SimpleGraph.dist_self,Nat.add_zero] using
      source_metadata_deadline G hG ids source payload
  · intro v hv ih
    change v ≠ source at hv
    change 0 < (state G ids source payload
      (2*GraphData.radius G source+2+G.dist source (parentVertex G source v))
      (parentVertex G source v)).metadata.n at ih
    cases hp : parentPort G source v with
    | none => exact False.elim (parentPort_ne_none G hG source v hv hp)
    | some p =>
      have hparent : parentVertex G source v = neighbor G v p := by simp only [parentVertex,hp]
      rw [hparent] at ih
      let time := 2*GraphData.radius G source+2+G.dist source (neighbor G v p)
      have hd := parentPort_some_depth G source v hp
      have ht : 2*GraphData.radius G source+2+G.dist source v = time+1 := by
        dsimp only [time]
        omega
      rw [ht]
      by_cases hn : 0 < (state G ids source payload time v).metadata.n
      · rw [metadata_persists G ids source payload time v hn]
        exact hn
      · have ha : 0 < (state G ids source payload (time+1) v).level := by
          apply (active_iff G hG ids source payload (time+1) v).mpr
          dsimp only [time]
          omega
        have hcanonical := parent_active G hG ids source payload (time+1) v ha
        rw [state_metadata_step]
        simp only [discover,hn,if_false,state_input,inputAt,hv,Option.isSome_none,
          Bool.false_eq_true,hcanonical,hp]
        exact ih

theorem metadata_at_stop (hn : 2 ≤ Fintype.card Id) (v : Id) :
    0 < (state G ids source payload (8*GraphData.radius G source) v).metadata.n := by
  have hr := GraphData.radius_pos G hG source hn
  have hd := GraphData.dist_le_radius G source v
  have hb : 2*GraphData.radius G source+2+G.dist source v ≤ 8*GraphData.radius G source := by omega
  have hav := metadata_deadline G hG ids source payload v
  have hp := metadata_persists_later G ids source payload
    (2*GraphData.radius G source+2+G.dist source v) v hav
    (8*GraphData.radius G source-(2*GraphData.radius G source+2+G.dist source v))
  rw [Nat.add_sub_of_le hb] at hp
  simpa only [hp] using hav

theorem finished_before (time : ℕ) (v : Id)
    (ht : time < 8*GraphData.radius G source) :
    finished (state G ids source payload time v) = false := by
  unfold finished
  apply decide_eq_false
  intro hh
  have hc := metadata_correct G hG ids source payload time v hh.1
  have hb := hh.2
  rw [hc,state_clock] at hb
  change 8*GraphData.radius G source ≤ time at hb
  omega

theorem finished_at_stop (hn : 2 ≤ Fintype.card Id) (v : Id) :
    finished (state G ids source payload (8*GraphData.radius G source) v) = true := by
  apply decide_eq_true
  have hav := metadata_at_stop G hG ids source payload hn v
  refine ⟨hav,?_⟩
  rw [metadata_correct G hG ids source payload _ v hav,state_clock]
  exact le_rfl

end
end Congest.ConcreteBFS
