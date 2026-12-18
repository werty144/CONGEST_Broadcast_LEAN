import Congest.LocalTokenRandom

/-!
# The local random-token program refines its ideal request tapes

The proof compares the local execution with the unlimited ideal execution
until a local queue overflows. The final local overflow flags and distinct-ID
counters then characterize exactly the ideal congestion event. Ghost coins
are an analysis construction; node code only samples its resident tokens.
-/

namespace Congest.LocalTokenRefinement

open NetworkProgram NetworkProgram.Program LocalTokenRandom LocalWalkProgram Finset

universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]

/-- Stable walk fields; scratch arrival queues, serialization slots and the
next sampled choice are reset by the next batch. -/
structure Core (state : WalkExecution.State Token Id) (t : ℕ)
    (node : Id → LocalWalkProgram.Memory Id Token) : Prop where
  resident : ∀ v, (node v).resident = state.present.filter (fun i => state.location i = some v)
  seen : ∀ v, (node v).seen = state.seen v
  previous : ∀ v, (node v).previous = state.previous v
  users : ∀ v w, (node v).users w = state.users s(v,w)
  overflow : ∀ v, (node v).overflow = false
  round : ∀ v, (node v).round = t
  stamp : ∀ v, (node v).stamp = state.firstTime v

variable (G : SimpleGraph Id) [DecidableRel G.Adj]

/-- Updating only scratch fields and the sampled choice suffices to obtain
the exact prepared memory used in the one-batch refinement. -/
theorem prepare_eq (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (node : Global G (LocalWalkProgram.Frame Id Token))
    (hcore : Core state t node) (hflag : state.overflow = false)
    (hchoice : ∀ v, (node v).chosen = (LocalWalkProgram.projection state request t v).chosen) (v : Id) :
    LocalWalkProgram.prepare B (view G v) (node v) =
      LocalWalkProgram.prepare B (view G v) (LocalWalkProgram.projection state request t v) := by
  cases h : node v with
  | mk resident chosen seen previous users arrivals overflow slot round stamp =>
    have hr := hcore.resident v
    have hs := hcore.seen v
    have hp := hcore.previous v
    have hu := funext (hcore.users v)
    have ho := hcore.overflow v
    have ht := hcore.round v
    have hm := hcore.stamp v
    have hc := hchoice v
    simp only [h] at hr hs hp hu ho ht hm hc
    subst resident seen previous users overflow round stamp chosen
    simp only [LocalWalkProgram.prepare,LocalWalkProgram.projection,LocalWalkProgram.outgoing,hflag]

theorem requested_nonadj (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (v w : Id) (hadj : ¬G.Adj v w) :
    WalkExecution.requested request t state s(v,w) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hip,⟨a,b⟩,hr,he⟩ := mem_filter.mp hi
  have hab := hphysical i hip a b hr
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hadj hab
  · exact hadj hab.symm

theorem projected_users_all (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (hfits : ∀ d, (WalkExecution.queues request t state d).length ≤ B)
    (v w : Id) :
    (LocalWalkProgram.finish (view G v)
      (slotRun G (fun u => prepare B (view G u) (projection state request t u)) B v)).users w =
      (WalkExecution.update B request t state
        (Capacity.cap B (WalkExecution.queues request t state))).users s(v,w) := by
  by_cases hadj : G.Adj v w
  · exact projected_users_of_fits G B state request t hlocal hfits v w hadj
  · change _ ∪ _ = _ ∪ _
    rw [slotRun_users,slotRun_arrivals_nonadj G _ B v w hadj,
      requested_nonadj G state request t hphysical v w hadj]
    simp [prepare,view,hadj,projection]

theorem batch_core (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : WalkExecution.State Token Id) (request : WalkExecution.Tape Token Id) (t : ℕ)
    (node : Global G (LocalWalkProgram.Frame Id Token))
    (hcore : Core state t node) (hflag : state.overflow = false)
    (hchoice : ∀ v, (node v).chosen = (projection state request t v).chosen)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (hfits : ∀ d, (WalkExecution.queues request t state d).length ≤ B)
    (choices : (LocalWalkProgram.batch (Id := Id) B bits encode).Choices) :
    Core (WalkExecution.update B request t state
      (Capacity.cap B (WalkExecution.queues request t state))) (t+1)
      ((LocalWalkProgram.batch B bits encode).eval G node choices) := by
  rw [batch_eval]
  have hp : (fun u => prepare B (view G u) (node u)) =
      (fun u => prepare B (view G u) (projection state request t u)) :=
    funext (prepare_eq G B state request t node hcore hflag hchoice)
  rw [hp]
  constructor
  · exact projected_resident G B state request t hlocal hphysical
  · exact projected_seen G B state request t hlocal hphysical
  · intro v
    exact funext (projected_previous G B state request t hlocal hphysical v)
  · exact projected_users_all G B state request t hlocal hphysical hfits
  · exact (projected_no_overflow_iff G B state request t hflag hlocal hphysical).mpr hfits
  · intro v
    change (slotRun G _ B v).round+1 = t+1
    rw [slotRun_round]
    rfl
  · exact projected_stamp G B state request t hlocal hphysical

theorem batch_flag (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : WalkExecution.State Token Id) (request : WalkExecution.Tape Token Id) (t : ℕ)
    (node : Global G (LocalWalkProgram.Frame Id Token))
    (hcore : Core state t node) (hflag : state.overflow = false)
    (hchoice : ∀ v, (node v).chosen = (projection state request t v).chosen)
    (hlocal : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → state.location i = some u)
    (hphysical : ∀ i ∈ state.present, ∀ u w, request t i = some (u,w) → G.Adj u w)
    (choices : (LocalWalkProgram.batch (Id := Id) B bits encode).Choices) :
    (∀ v, ((LocalWalkProgram.batch B bits encode).eval G node choices v).overflow = false) ↔
      ∀ d, (WalkExecution.queues request t state d).length ≤ B := by
  rw [batch_eval]
  have hp : (fun u => prepare B (view G u) (node u)) =
      (fun u => prepare B (view G u) (projection state request t u)) :=
    funext (prepare_eq G B state request t node hcore hflag hchoice)
  rw [hp]
  exact projected_no_overflow_iff G B state request t hflag hlocal hphysical

theorem batch_flag_persistent (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalWalkProgram.Frame Id Token))
    (choices : (LocalWalkProgram.batch (Id := Id) B bits encode).Choices) (v : Id)
    (hflag : ((LocalWalkProgram.batch B bits encode).eval G node choices v).overflow = false) :
    (node v).overflow = false := by
  rw [batch_eval,batch_overflow] at hflag
  exact (Bool.or_eq_false_iff.mp hflag).1

noncomputable section

/-- Local stopped marks characterize dead ideal tokens, while every live
ideal token remains physically at its ideal vertex before any overflow. -/
structure Aligned (state : WalkExecution.State Token Id) (position : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token)) : Prop where
  live : ∀ i v, position i = some v → state.location i = some v
  stopped_sound : ∀ v i, i ∈ (node v).stopped → position i = none
  stopped_complete : ∀ v i, state.location i = some v → position i = none → i ∈ (node v).stopped

def stepRequest (blue : Id → Bool) (position : Token → Option Id)
    (samples : Id → Token → Option Id) : Token → Option (Id × Id) := fun i =>
  match position i with
  | none => none
  | some v => if blue v then none else (samples v i).map (fun w => (v,w))

def sampled (node : Global G (LocalTokenRandom.Frame Id Token))
    (samples : Id → Token → Option Id) : Global G (LocalTokenRandom.Frame Id Token) :=
  fun v => LocalTokenRandom.choose.update (view G v) (node v) (samples v)

theorem sampled_core (state : WalkExecution.State Token Id) (t : ℕ)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (samples : Id → Token → Option Id) :
    Core state t (fun v => (sampled G node samples v).walk) :=
  ⟨hcore.resident,hcore.seen,hcore.previous,hcore.users,hcore.overflow,hcore.round,hcore.stamp⟩

theorem stepRequest_local (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (node : Global G (LocalTokenRandom.Frame Id Token))
    (halign : Aligned G state position node) (samples : Id → Token → Option Id)
    (i : Token) (v w : Id) (hr : stepRequest blue position samples i = some (v,w)) :
    state.location i = some v := by
  cases hp : position i with
  | none => simp [stepRequest,hp] at hr
  | some u =>
      cases hb : blue u <;> simp only [stepRequest,hp,hb,Bool.false_eq_true,if_false,if_true] at hr
      · obtain ⟨z,hz,heq⟩ := Option.map_eq_some_iff.mp hr
        have huv : u = v := congrArg Prod.fst heq
        exact huv ▸ halign.live i u hp
      · cases hr

theorem sampled_choice (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (t : ℕ)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hpresent : state.present = univ) (hblue : ∀ v, (node v).blue = blue v)
    (samples : Id → Token → Option Id) (v : Id) :
    (sampled G node samples v).walk.chosen =
      (projection state (fun _ => stepRequest blue position samples) t v).chosen := by
  funext i
  cases hp : position i with
  | none =>
      by_cases hm : i ∈ (node v).walk.resident
      · have hm' : i ∈ state.present.filter (fun j => state.location j = some v) := by
          rw [← hcore.resident v]
          exact hm
        have hl : state.location i = some v := (mem_filter.mp hm').2
        have hs := halign.stopped_complete v i hl hp
        simp [sampled,LocalTokenRandom.choose,hm,hs,projection,stepRequest,hp]
      · simp [sampled,LocalTokenRandom.choose,hm,projection,stepRequest,hp]
  | some u =>
      have hloc := halign.live i u hp
      by_cases huv : u = v
      · subst u
        have hm : i ∈ (node v).walk.resident := by rw [hcore.resident,hpresent]; simp [hloc]
        have hs : i ∉ (node v).stopped := by
          intro hi
          have hn := halign.stopped_sound v i hi
          simp [hp] at hn
        cases hc : samples v i <;> cases hb : blue v <;>
          simp [sampled,LocalTokenRandom.choose,hm,hs,hblue,hb,projection,stepRequest,hp,hc]
      · have hm : i ∉ (node v).walk.resident := by
          rw [hcore.resident,hpresent]
          simp [hloc,huv]
        cases hc : samples u i <;> cases hb : blue u <;>
          simp [sampled,LocalTokenRandom.choose,hm,projection,stepRequest,hp,hb,hc,huv]

theorem next_none (blue : Id → Bool) (position : Token → Option Id)
    (samples : Id → Token → Option Id) (i : Token) (hp : position i = none) :
    LocalTokenRandom.next blue position samples i = none := by
  simp [LocalTokenRandom.next,LocalTokenRandom.owner,LocalRandomness.optionalSelected,hp]

theorem next_some (blue : Id → Bool) (position : Token → Option Id)
    (samples : Id → Token → Option Id) (i : Token) (v : Id) (hp : position i = some v) :
    LocalTokenRandom.next blue position samples i = if blue v then some v else samples v i := by
  cases hb : blue v <;>
    simp [LocalTokenRandom.next,LocalTokenRandom.owner,LocalRandomness.optionalSelected,hp,hb]

theorem sampled_stopped_sound (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (t : ℕ)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hblue : ∀ v, (node v).blue = blue v) (samples : Id → Token → Option Id)
    (v : Id) (i : Token) (hi : i ∈ (sampled G node samples v).stopped) :
    LocalTokenRandom.next blue position samples i = none := by
  change i ∈ (if (node v).blue then (node v).stopped else
    (node v).stopped ∪ (node v).walk.resident.filter (fun i => samples v i = none)) at hi
  by_cases hb : (node v).blue = true
  · rw [if_pos hb] at hi
    exact next_none blue position samples i (halign.stopped_sound v i hi)
  · rw [if_neg hb] at hi
    rcases mem_union.mp hi with hs | hr
    · exact next_none blue position samples i (halign.stopped_sound v i hs)
    · obtain ⟨hm,hcoin⟩ := mem_filter.mp hr
      have hm' : i ∈ state.present.filter (fun j => state.location j = some v) := by
        rw [← hcore.resident v]
        exact hm
      have hloc : state.location i = some v := (mem_filter.mp hm').2
      cases hp : position i with
      | none => exact next_none blue position samples i hp
      | some w =>
          have hwv := Option.some.inj ((halign.live i w hp).symm.trans hloc)
          subst w
          rw [next_some blue position samples i v hp,if_neg (by simpa [hblue] using hb),hcoin]

def advance (B t : ℕ) (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (samples : Id → Token → Option Id) : WalkExecution.State Token Id :=
  WalkExecution.update B (fun _ => stepRequest blue position samples) t state
    (WalkExecution.queues (fun _ => stepRequest blue position samples) t state)

theorem advance_present (B t : ℕ) (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (samples : Id → Token → Option Id) :
    (advance B t blue state position samples).present = state.present :=
  WalkExecution.unlimitedStep_present B (fun _ => stepRequest blue position samples) t state

theorem advance_location_none (B t : ℕ) (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (samples : Id → Token → Option Id)
    (hpresent : state.present = univ) (i : Token)
    (hr : stepRequest blue position samples i = none) :
    (advance B t blue state position samples).location i = state.location i := by
  simp [advance,WalkExecution.update,hpresent,hr]

theorem advance_location_some (B t : ℕ) (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (samples : Id → Token → Option Id)
    (hpresent : state.present = univ) (i : Token) (v w : Id)
    (hr : stepRequest blue position samples i = some (v,w)) :
    (advance B t blue state position samples).location i = some w := by
  simp [advance,WalkExecution.update,hpresent,hr,WalkExecution.mem_queues]

theorem advance_live (B t : ℕ) (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (node : Global G (LocalTokenRandom.Frame Id Token))
    (halign : Aligned G state position node) (hpresent : state.present = univ)
    (samples : Id → Token → Option Id) (i : Token) (w : Id)
    (hw : LocalTokenRandom.next blue position samples i = some w) :
    (advance B t blue state position samples).location i = some w := by
  cases hp : position i with
  | none => rw [next_none blue position samples i hp] at hw; cases hw
  | some v =>
      rw [next_some blue position samples i v hp] at hw
      cases hb : blue v
      · simp only [hb,Bool.false_eq_true,if_false] at hw
        exact advance_location_some B t blue state position samples hpresent i v w
          (by simp [stepRequest,hp,hb,hw])
      · simp only [hb,if_true] at hw
        have hvw := Option.some.inj hw
        subst w
        rw [advance_location_none B t blue state position samples hpresent i
          (by simp [stepRequest,hp,hb])]
        exact halign.live i v hp

theorem advance_stopped_complete (B t : ℕ) (blue : Id → Bool)
    (state : WalkExecution.State Token Id) (position : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hpresent : state.present = univ) (hblue : ∀ v, (node v).blue = blue v)
    (samples : Id → Token → Option Id) (v : Id) (i : Token)
    (hloc : (advance B t blue state position samples).location i = some v)
    (hdead : LocalTokenRandom.next blue position samples i = none) :
    i ∈ (sampled G node samples v).stopped := by
  cases hp : position i with
  | none =>
      rw [advance_location_none B t blue state position samples hpresent i
        (by simp [stepRequest,hp])] at hloc
      have hs := halign.stopped_complete v i hloc hp
      change i ∈ (if (node v).blue then (node v).stopped else
        (node v).stopped ∪ (node v).walk.resident.filter _)
      split_ifs <;> simp [hs]
  | some w =>
      rw [next_some blue position samples i w hp] at hdead
      have hb : blue w = false := by
        cases h : blue w
        · rfl
        · simp [h] at hdead
      have hc : samples w i = none := by simpa [hb] using hdead
      rw [advance_location_none B t blue state position samples hpresent i
        (by simp [stepRequest,hp,hb,hc])] at hloc
      have hwv := Option.some.inj ((halign.live i w hp).symm.trans hloc)
      subst w
      have hm : i ∈ (node v).walk.resident := by rw [hcore.resident,hpresent]; simp [hloc]
      simp [sampled,LocalTokenRandom.choose,hblue,hb,hm,hc]

theorem advance_aligned (B t : ℕ) (blue : Id → Bool)
    (state : WalkExecution.State Token Id) (position : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hpresent : state.present = univ) (hblue : ∀ v, (node v).blue = blue v)
    (samples : Id → Token → Option Id) :
    Aligned G (advance B t blue state position samples)
      (LocalTokenRandom.next blue position samples) (sampled G node samples) :=
  ⟨advance_live G B t blue state position node halign hpresent samples,
    sampled_stopped_sound G blue state position t node hcore halign hblue samples,
    advance_stopped_complete G B t blue state position node hcore halign hpresent hblue samples⟩

def batchChoices (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices) :
    (LocalWalkProgram.batch (Id := Id) B bits encode).Choices :=
  unframeChoices (LocalTokenRandom.Frame Id Token) (LocalWalkProgram.batch B bits encode) choices.2.2.1

theorem body_walk (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices) (v : Id) :
    ((LocalTokenRandom.body B bits encode).eval G node choices v).walk =
      (LocalWalkProgram.batch B bits encode).eval G
        (fun u => (sampled G node (LocalTokenRandom.coins B bits encode choices) u).walk)
        (batchChoices B bits encode choices) v := by
  simp only [LocalTokenRandom.body,eval_seq,LocalTokenRandom.move,eval_focus]
  rfl

theorem body_stopped (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices) (v : Id) :
    ((LocalTokenRandom.body B bits encode).eval G node choices v).stopped =
      (sampled G node (LocalTokenRandom.coins B bits encode choices) v).stopped := by
  simp only [LocalTokenRandom.body,eval_seq,LocalTokenRandom.move,eval_focus]
  rfl

theorem body_flag_persistent (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices) (v : Id)
    (hflag : ((LocalTokenRandom.body B bits encode).eval G node choices v).walk.overflow = false) :
    (node v).walk.overflow = false := by
  rw [body_walk] at hflag
  exact batch_flag_persistent G B bits encode _ _ v hflag

theorem body_flag (B bits t : ℕ) (encode : Token ↪ Fin (2^bits))
    (blue : Id → Bool) (state : WalkExecution.State Token Id) (position : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hpresent : state.present = univ) (hflag : state.overflow = false)
    (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices)
    (hphysical : ∀ i u w,
      stepRequest blue position (LocalTokenRandom.coins B bits encode choices) i = some (u,w) → G.Adj u w) :
    (∀ v, ((LocalTokenRandom.body B bits encode).eval G node choices v).walk.overflow = false) ↔
      ∀ d, (WalkExecution.queues
        (fun _ => stepRequest blue position (LocalTokenRandom.coins B bits encode choices)) t state d).length ≤ B := by
  simp only [body_walk]
  exact batch_flag G B bits encode state _ t _
    (sampled_core G state t node hcore _) hflag
    (sampled_choice G blue state position t node hcore halign hpresent hblue _)
    (fun i _ u w hr => stepRequest_local G blue state position node halign _ i u w hr)
    (fun i _ u w hr => hphysical i u w hr) _

theorem cap_full (B : ℕ) (state : WalkExecution.State Token Id)
    (request : WalkExecution.Tape Token Id) (t : ℕ)
    (hfits : ∀ d, (WalkExecution.queues request t state d).length ≤ B) :
    Capacity.cap B (WalkExecution.queues request t state) = WalkExecution.queues request t state := by
  funext d
  exact List.take_of_length_le (hfits d)

theorem body_core (B bits t : ℕ) (encode : Token ↪ Fin (2^bits))
    (blue : Id → Bool) (state : WalkExecution.State Token Id) (position : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hpresent : state.present = univ) (hflag : state.overflow = false)
    (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices)
    (hphysical : ∀ i u w,
      stepRequest blue position (LocalTokenRandom.coins B bits encode choices) i = some (u,w) → G.Adj u w)
    (hfits : ∀ d, (WalkExecution.queues
      (fun _ => stepRequest blue position (LocalTokenRandom.coins B bits encode choices)) t state d).length ≤ B) :
    Core (advance B t blue state position (LocalTokenRandom.coins B bits encode choices)) (t+1)
      (fun v => ((LocalTokenRandom.body B bits encode).eval G node choices v).walk) := by
  simp only [body_walk]
  have hc := batch_core G B bits encode state _ t _
    (sampled_core G state t node hcore _) hflag
    (sampled_choice G blue state position t node hcore halign hpresent hblue _)
    (fun i _ u w hr => stepRequest_local G blue state position node halign _ i u w hr)
    (fun i _ u w hr => hphysical i u w hr) hfits (batchChoices B bits encode choices)
  rw [cap_full B state _ t hfits] at hc
  exact hc

theorem body_aligned (B bits t : ℕ) (encode : Token ↪ Fin (2^bits))
    (blue : Id → Bool) (state : WalkExecution.State Token Id) (position : Token → Option Id)
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hcore : Core state t (fun v => (node v).walk)) (halign : Aligned G state position node)
    (hpresent : state.present = univ) (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices) :
    Aligned G (advance B t blue state position (LocalTokenRandom.coins B bits encode choices))
      (LocalTokenRandom.next blue position (LocalTokenRandom.coins B bits encode choices))
      ((LocalTokenRandom.body B bits encode).eval G node choices) := by
  have hh := advance_aligned G B t blue state position node hcore halign hpresent hblue
    (LocalTokenRandom.coins B bits encode choices)
  constructor
  · exact hh.live
  · intro v i hi
    rw [body_stopped] at hi
    exact hh.stopped_sound v i hi
  · intro v i hloc hdead
    rw [body_stopped]
    exact hh.stopped_complete v i hloc hdead

theorem advance_no_overflow (B t : ℕ) (blue : Id → Bool) (state : WalkExecution.State Token Id)
    (position : Token → Option Id) (samples : Id → Token → Option Id)
    (hflag : state.overflow = false)
    (hfits : ∀ d, (WalkExecution.queues (fun _ => stepRequest blue position samples) t state d).length ≤ B) :
    (advance B t blue state position samples).overflow = false := by
  change (state.overflow || decide (∃ d,
    B < (WalkExecution.queues (fun _ => stepRequest blue position samples) t state d).length)) = false
  rw [hflag,Bool.false_or,decide_eq_false_iff_not]
  rintro ⟨d,hd⟩
  exact (Nat.not_lt_of_ge (hfits d)) hd

end
end Congest.LocalTokenRefinement
