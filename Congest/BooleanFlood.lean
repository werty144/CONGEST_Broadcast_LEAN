import Congest.NetworkProgram
import Congest.GraphData

/-!
# A fully local global-OR check

Flooding one Boolean for twice the source radius computes the global OR at
every node. This replaces the paper's tree aggregation/broadcast primitive
with the same 2R round bound. The code needs only learned R and its ordinary
neighbor inbox; it contains no graph-dependent tree or global oracle.
-/

namespace Congest.BooleanFlood

open NetworkProgram
universe u

abbrev State (Id : Type u) : View Id → Type u := fun _ => ULift.{u} Bool

def encoding : ULift.{u} Bool ↪ Fin 2 where
  toFun value := if value.down then 1 else 0
  inj' := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases a <;> cases b <;> simp_all

def round (Id : Type u) : LocalRound (State Id) (State Id) (ULift.{u} Bool) where
  send _ value _ := some value
  update view value inbox :=
    ⟨value.down || decide (∃ port : Port view, inbox port = some ⟨true⟩)⟩

def program (Id : Type u) (R : ℕ) : Program Id (State Id) (State Id) :=
  (Program.exchange (ULift.{u} Bool) 1 encoding (round Id)).iterate (2*R)

variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

def execution (initial : Program.Global G (State Id)) : ℕ → Program.Global G (State Id)
  | 0 => initial
  | t+1 => Program.roundEval G (round Id) (execution initial t)

theorem step_true (state : Program.Global G (State Id)) (v : Id) :
    (Program.roundEval G (round Id) state v).down = true ↔
      (state v).down = true ∨ ∃ u, G.Adj v u ∧ (state u).down = true := by
  change ((state v).down || decide (∃ port : Port (Program.view G v),
    some (state port.val) = some ⟨true⟩)) = true ↔ _
  rw [Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (h | ⟨port,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨port.val,Program.port_adj G v port,congrArg ULift.down (Option.some.inj h)⟩
  · rintro (h | ⟨w,hw,h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩,?_⟩
      apply congrArg some
      exact ULift.ext _ _ h

theorem sound (initial : Program.Global G (State Id)) (t : ℕ) (v : Id)
    (h : (execution G initial t v).down = true) : ∃ u, (initial u).down = true := by
  induction t generalizing v with
  | zero => exact ⟨v,h⟩
  | succ t ih =>
      rcases (step_true G _ v).mp h with hold | ⟨u,_hu,hu⟩
      · exact ih v hold
      · exact ih u hu

theorem persists (initial : Program.Global G (State Id)) {s t : ℕ} (hst : s ≤ t) (v : Id)
    (h : (execution G initial s v).down = true) : (execution G initial t v).down = true := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ht ih => exact (step_true G _ v).mpr (Or.inl ih)

theorem execution_shift (initial : Program.Global G (State Id)) (t : ℕ) :
    execution G (Program.roundEval G (round Id) initial) t = execution G initial (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (Program.roundEval G (round Id)) ih

theorem along_walk {u v : Id} (walk : G.Walk u v) (initial : Program.Global G (State Id))
    (h : (initial u).down = true) : (execution G initial walk.length v).down = true := by
  induction walk generalizing initial with
  | nil => exact h
  | @cons u v w hadj tail ih =>
      have hnext : (Program.roundEval G (round Id) initial v).down = true :=
        (step_true G initial v).mpr (Or.inr ⟨u,G.symm hadj,h⟩)
      have htail := ih (Program.roundEval G (round Id) initial) hnext
      rw [execution_shift] at htail
      exact htail

theorem radius_global_or (hG : G.Connected) (source : Id) (R : ℕ)
    (hR : ∀ v, G.dist source v ≤ R) (initial : Program.Global G (State Id)) (v : Id) :
    (execution G initial (2*R) v).down = true ↔ ∃ u, (initial u).down = true := by
  constructor
  · exact sound G initial (2*R) v
  · rintro ⟨u,hu⟩
    obtain ⟨walk,hlen⟩ := hG.exists_walk_length_eq_dist u v
    have hd : G.dist u v ≤ 2*R := by
      have htriangle : G.dist u v ≤ G.dist u source+G.dist source v := hG.dist_triangle
      have huR : G.dist u source ≤ R := by rw [SimpleGraph.dist_comm]; exact hR u
      have hvR := hR v
      omega
    exact persists G initial (hlen.trans_le hd) v (along_walk G walk initial hu)

theorem eval_refines (R : ℕ) (initial : Program.Global G (State Id))
    (choices : (program Id R).Choices) :
    (program Id R).eval G initial choices = execution G initial (2*R) := by
  have h : ∀ t (choices : ((Program.exchange (ULift.{u} Bool) 1 encoding (round Id)).iterate t).Choices),
      ((Program.exchange (ULift.{u} Bool) 1 encoding (round Id)).iterate t).eval G initial choices =
        execution G initial t := by
    intro t
    induction t with
    | zero => intro choices; rfl
    | succ t ih =>
        intro choices
        change Program.roundEval G (round Id)
          (((Program.exchange (ULift.{u} Bool) 1 encoding (round Id)).iterate t).eval G initial choices.1) = _
        rw [ih]
        rfl
  exact h (2*R) choices

theorem correct (hG : G.Connected) (source : Id) (R : ℕ) (hR : ∀ v, G.dist source v ≤ R)
    (initial : Program.Global G (State Id)) (choices : (program Id R).Choices) :
    ∀ v, ((program Id R).eval G initial choices v).down = true ↔ ∃ u, (initial u).down = true := by
  rw [eval_refines]
  exact radius_global_or G hG source R hR initial

theorem rounds (R : ℕ) : (program Id R).rounds = 2*R := by
  simp only [program,Program.iterate_rounds,Program.rounds,Nat.mul_one]

theorem bits (R : ℕ) : (program Id R).maxBits ≤ 1 := Program.iterate_bits _ _

end Congest.BooleanFlood
