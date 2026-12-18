import Congest.LocalTokenSupport

/-! Blue nodes never mark a token dead, so their final resident IDs are
exactly the successful ideal tokens that terminated at those nodes. -/

namespace Congest.LocalTokenBlue

open NetworkProgram NetworkProgram.Program LocalTokenRandom LocalTokenRefinement LocalTokenRun Finset
noncomputable section
universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem body_stopped_blue (B bits : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (choices : (LocalTokenRandom.body (Id := Id) B bits encode).Choices)
    (v : Id) (hb : (node v).blue = true) :
    ((LocalTokenRandom.body B bits encode).eval G node choices v).stopped = (node v).stopped := by
  rw [body_stopped]
  simp only [sampled,LocalTokenRandom.choose,hb,if_true]

theorem run_stopped_blue (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (v : Id) (hb : (node v).blue = true) :
    ((LocalTokenRandom.run B bits T encode).eval G node choices v).stopped = (node v).stopped := by
  induction T with
  | zero => rfl
  | succ T ih =>
      change ((LocalTokenRandom.body B bits encode).eval G
        ((LocalTokenRandom.run B bits T encode).eval G node choices.1) choices.2 v).stopped = _
      rw [body_stopped_blue G B bits encode _ choices.2 v (by rw [run_blue]; exact hb)]
      exact ih choices.1

/-- A blue endpoint holds exactly the tokens whose ideal final state is
that endpoint. A dead token cannot masquerade as a blue success. -/
theorem resident_iff_ghost (blue : Id → Bool) (initial : Token → Option Id)
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅) (hblue : ∀ v, (node v).blue = blue v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hphysical : Physical G (tape blue initial B bits encode T choices) T)
    (hpass : ∀ v, ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk.overflow = false)
    (v : Id) (hv : blue v = true) (i : Token) :
    i ∈ ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk.resident ↔
      LocalTokenRandom.ghost blue initial B bits encode T choices (Fin.last T) i = some v := by
  obtain ⟨hc,ha,_⟩ := run_refines_of_pass G blue initial B bits T encode node
    hinit hstop hblue choices hphysical hpass
  have hs : ((LocalTokenRandom.run B bits T encode).eval G node choices v).stopped = ∅ := by
    rw [run_stopped_blue G B bits T encode node choices v ((hblue v).trans hv),hstop]
  rw [hc.resident v,reference_present,← reference_position]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro hloc
    cases hp : (reference blue initial B bits encode T choices).position i with
    | none =>
        have hmark := ha.stopped_complete v i hloc hp
        rw [hs] at hmark
        exact (notMem_empty i hmark).elim
    | some w =>
        have hsame : w = v := Option.some.inj ((ha.live i w hp).symm.trans hloc)
        exact congrArg some hsame
  · intro hp
    exact ha.live i v hp

theorem resident_iff_ghost_of_positive (initial : Token → Option Id) (B bits T : ℕ)
    (encode : Token ↪ Fin (2^bits)) (node : Global G (LocalTokenRandom.Frame Id Token))
    (hinit : Core (WalkExecution.initial initial) 0 (fun v => (node v).walk))
    (hstop : ∀ v, (node v).stopped = ∅)
    (hpolicy : ∀ u v, 0 < (node u).policy.weight (some v) → G.Adj u v)
    (choices : (LocalTokenRandom.run (Id := Id) B bits T encode).Choices)
    (hchoices : 0 < ((LocalTokenRandom.run B bits T encode).law G node).weight choices)
    (haccepted : Accepted G B ((LocalTokenRandom.run B bits T encode).eval G node choices))
    (v : Id) (hv : (node v).blue = true) (i : Token) :
    i ∈ ((LocalTokenRandom.run B bits T encode).eval G node choices v).walk.resident ↔
      LocalTokenRandom.ghost (fun v => (node v).blue) initial B bits encode T choices (Fin.last T) i = some v :=
  resident_iff_ghost G (fun v => (node v).blue) initial B bits T encode node hinit hstop (fun _ => rfl)
    choices (LocalTokenSupport.physical_of_positive G initial B bits T encode node hpolicy choices hchoices)
    (fun u => ((localReject_eq_false G B _ u).mp (haccepted u)).1) v hv i

end
end Congest.LocalTokenBlue
