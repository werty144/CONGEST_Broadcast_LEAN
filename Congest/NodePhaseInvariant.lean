import Congest.NodePhase

/-! Structural invariants of the complete local construction phase. -/

namespace Congest.NodePhase

open NetworkProgram NetworkProgram.Program

universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem iterate_field {S : View Id → Type u} {A : Type*}
    (program : Program Id S S) (read : ∀ view, S view → A)
    (hread : ∀ state choices v, read (view G v) (program.eval G state choices v) =
      read (view G v) (state v))
    (T : ℕ) (state : Global G S) (choices : (program.iterate T).Choices) (v : Id) :
    read (view G v) ((program.iterate T).eval G state choices v) = read (view G v) (state v) := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [eval_iterate_succ,hread]
      exact ih choices.1

theorem flow_colors (n r H : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (state : Global G (Colored Id)) (choices : (flowProgram Id n r H hn hr hrn).Choices) (v : Id) :
    ((flowProgram Id n r H hn hr hrn).eval G state choices v).1 = state v := by
  simp only [flowProgram,eval_seq,eval_local,eval_frame]

theorem creation_colors (n r : ℕ)
    (state : Global G (fun view => Colors Id × NodeFlow.State Id n view))
    (choices : (creationProgram (Id := Id) n r).Choices) (v : Id) :
    ((creationProgram n r).eval G state choices v).colors = (state v).1 := rfl

theorem sampling_colors (r B bits T : ℕ) (encode : Token Id r ↪ Fin (2^bits))
    (state : Global G (State Id r)) (choices : (sampling r B bits T encode).Choices) (v : Id) :
    ((sampling r B bits T encode).eval G state choices v).colors = (state v).colors := by
  simp only [sampling,eval_focus]

theorem check_colors (r B : ℕ) (treeOr : Program Id (CheckFrame Id) (CheckFrame Id))
    (state : Global G (State Id r)) (choices : (check B treeOr).Choices) (v : Id) :
    ((check B treeOr).eval G state choices v).colors = (state v).colors := by
  simp only [check,eval_focus]

theorem ack_colors (r B bits T : ℕ) (encode : Token Id r ↪ Fin (2^bits))
    (state : Global G (State Id r)) (choices : (acknowledgements r B bits T encode).Choices) (v : Id) :
    ((acknowledgements r B bits T encode).eval G state choices v).colors = (state v).colors := by
  simp only [acknowledgements,eval_seq,eval_local,eval_focus,initializeAck]

theorem keepBody_colors_removed (r B bits : ℕ) (encode : (Token Id r × Tag r) ↪ Fin (2^bits))
    (state : Global G (State Id r)) (choices : (keepBody r B bits encode).Choices) (v : Id) :
    (((keepBody r B bits encode).eval G state choices v).colors,
      ((keepBody r B bits encode).eval G state choices v).removed) =
    ((state v).colors,(state v).removed) := by
  simp only [keepBody,eval_seq,eval_local,eval_focus,keepChoose]

theorem finalization_colors_removed (r B bits T : ℕ)
    (encode : (Token Id r × Tag r) ↪ Fin (2^bits))
    (state : Global G (State Id r)) (choices : (finalization r B bits T encode).Choices) (v : Id) :
    (((finalization r B bits T encode).eval G state choices v).colors,
      ((finalization r B bits T encode).eval G state choices v).removed) =
    ((state v).colors,remove (view G v) (state v)) := by
  simp only [finalization,eval_seq,eval_local,eval_focus,initializeKeep]

theorem finalization_colors (r B bits T : ℕ)
    (encode : (Token Id r × Tag r) ↪ Fin (2^bits))
    (state : Global G (State Id r)) (choices : (finalization r B bits T encode).Choices) (v : Id) :
    ((finalization r B bits T encode).eval G state choices v).colors = (state v).colors :=
  congrArg Prod.fst (finalization_colors_removed G r B bits T encode state choices v)

theorem finalization_removed_red (r B bits T : ℕ)
    (encode : (Token Id r × Tag r) ↪ Fin (2^bits))
    (state : Global G (State Id r)) (choices : (finalization r B bits T encode).Choices) (v : Id)
    (hremove : ((finalization r B bits T encode).eval G state choices v).removed = true) :
    ((finalization r B bits T encode).eval G state choices v).colors.red = true := by
  rw [finalization_colors]
  have h := congrArg Prod.snd (finalization_colors_removed G r B bits T encode state choices v)
  change ((finalization r B bits T encode).eval G state choices v).removed =
    remove (view G v) (state v) at h
  rw [h] at hremove
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hremove).1).2

theorem program_colors (n r H B bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id))
    (state : Global G (Input Id))
    (choices : (program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).Choices) (v : Id) :
    ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v).colors =
      recolor (state v) ((choices.1 v).down) := by
  simp only [program,eval_seq,finalization_colors,ack_colors,check_colors,sampling_colors,
    creation_colors,flow_colors]
  rfl

theorem program_removed_red (n r H B bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id))
    (state : Global G (Input Id))
    (choices : (program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).Choices) (v : Id)
    (hremove : ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v).removed = true) :
    ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v).colors.red = true := by
  exact finalization_removed_red G r B tagBits (8*H) tagEncode _ choices.2.2.2.2.2.2 v hremove

theorem program_member_decreases (n r H B bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id))
    (state : Global G (Input Id))
    (choices : (program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).Choices) (v : Id)
    (hm : (nextStatus ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v)).member = true) :
    (state v).member = true := by
  have h := (Bool.and_eq_true_iff.mp hm).1
  rw [program_colors] at h
  exact h

theorem program_source_kept (n r H B bits tagBits : ℕ)
    (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
    (encode : Token Id r ↪ Fin (2^bits))
    (tagEncode : (Token Id r × Tag r) ↪ Fin (2^tagBits))
    (treeOr : Program Id (CheckFrame Id) (CheckFrame Id))
    (state : Global G (Input Id))
    (choices : (program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).Choices) (v : Id)
    (hs : (state v).source = true) (hm : (state v).member = true) :
    (nextStatus ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v)).member = true := by
  have hcolors := program_colors G n r H B bits tagBits hn hr hrn encode tagEncode treeOr state choices v
  have hred : ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v).colors.red = false := by
    rw [hcolors]
    simp [recolor,hs]
  have hremove : ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v).removed = false := by
    cases h : ((program n r H B bits tagBits hn hr hrn encode tagEncode treeOr).eval G state choices v).removed
    · rfl
    · have hr := program_removed_red G n r H B bits tagBits hn hr hrn encode tagEncode treeOr state choices v h
      simp [hred] at hr
  simp [nextStatus,hremove,hcolors,recolor,hm]

end Congest.NodePhase
