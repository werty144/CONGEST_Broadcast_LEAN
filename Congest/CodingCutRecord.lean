import Congest.Benchmark
import Congest.TemporalEdgeSums
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Option.Basic

/-! Deterministic noninterference across an actual temporal cut.
Records contain the real encoded messages sent across that cut, including
silence. The input/output memories of the program are otherwise arbitrary. -/

namespace Congest.CodingCut

open NetworkProgram NetworkProgram.Program
open scoped BigOperators
noncomputable section
universe u

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Crossing (a : V → ℕ) (time : ℕ) :=
  { e : DirectedEdge G // a e.val.1 ≤ time ∧ time + 1 < a e.val.2 }

def Record {S T : View V → Type u} (code : Program V S T)
    (a : V → ℕ) (time width : ℕ) : Type u :=
  match code with
  | .local _ => PUnit
  | .exchange _ _ _ _ => Crossing G a time → Option (Fin (2^width))
  | .draw _ _ _ => PUnit
  | .seq first second => Record first a time width × Record second a (time + first.rounds) width

noncomputable instance recordFintype {S T : View V → Type u}
    (code : Program V S T) (a : V → ℕ) (time width : ℕ) :
    Fintype (Record G code a time width) := by
  induction code generalizing time with
  | «local» update => exact inferInstanceAs (Fintype PUnit)
  | exchange Message bits encode round =>
    exact inferInstanceAs (Fintype (Crossing G a time → Option (Fin (2^width))))
  | draw Coin finite random => exact inferInstanceAs (Fintype PUnit)
  | seq first second ihfirst ihsecond =>
    letI := ihfirst time
    letI := ihsecond (time + first.rounds)
    exact inferInstanceAs (Fintype (Record G first a time width ×
      Record G second a (time + first.rounds) width))

def slots {S T : View V → Type u} (code : Program V S T)
    (a : V → ℕ) (time : ℕ) : ℕ :=
  match code with
  | .local _ => 0
  | .exchange _ _ _ _ => Fintype.card (Crossing G a time)
  | .draw _ _ _ => 0
  | .seq first second => slots first a time + slots second a (time + first.rounds)

theorem card_record {S T : View V → Type u} (code : Program V S T)
    (a : V → ℕ) (time width : ℕ) :
    Fintype.card (Record G code a time width) = (2^width + 1)^(slots G code a time) := by
  induction code generalizing time with
  | «local» update => simp [Record, slots]
  | exchange Message bits encode round =>
    simp [Record, slots, Fintype.card_fun, Nat.add_comm]
  | draw Coin finite random => simp [Record, slots]
  | seq first second ihfirst ihsecond =>
    change Fintype.card (Record G first a time width ×
      Record G second a (time + first.rounds) width) = _
    rw [Fintype.card_prod, ihfirst, ihsecond]
    simp only [slots, pow_add]

def widen {bits width : ℕ} (h : bits ≤ width) : Fin (2^bits) ↪ Fin (2^width) :=
  Fin.castLEEmb (Nat.pow_le_pow_right (by decide) h)

def record {S T : View V → Type u} (code : Program V S T)
    (a : V → ℕ) (time width : ℕ) (hbits : code.maxBits ≤ width)
    (state : Global G S) (choices : code.Choices) : Record G code a time width :=
  match code with
  | .local _ => PUnit.unit
  | .exchange _ bits encode round => fun e =>
    (round.send (view G e.val.val.1) (state e.val.val.1)
      ⟨e.val.val.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.val.property⟩⟩).map
        (fun m => widen hbits (encode m))
  | .draw _ _ _ => PUnit.unit
  | .seq first second =>
    (record first a time width ((le_max_left _ _).trans hbits) state choices.1,
     record second a (time + first.rounds) width ((le_max_right _ _).trans hbits)
       (first.eval G state choices.1) choices.2)

def Agree {S : View V → Type u} (a : V → ℕ) (time : ℕ)
    (left right : Global G S) : Prop :=
  ∀ v, time < a v → left v = right v

theorem eval_agree_of_record_eq {S T : View V → Type u}
    (code : Program V S T) (hdet : Benchmark.Deterministic code)
    (a : V → ℕ) (time width : ℕ) (hbits : code.maxBits ≤ width)
    (left right : Global G S) (lc rc : code.Choices)
    (hstate : Agree G a time left right)
    (hrecord : record G code a time width hbits left lc =
      record G code a time width hbits right rc) :
    Agree G a (time + code.rounds) (code.eval G left lc) (code.eval G right rc) := by
  induction code generalizing time with
  | «local» update =>
    intro v hv
    simp only [rounds, Nat.add_zero] at hv
    simp only [eval, hstate v hv]
  | exchange Message bits encode round =>
    intro v hv
    have hv' : time + 1 < a v := hv
    have heq : left v = right v := hstate v (by omega)
    have hinbox : inbox G round left v = inbox G round right v := by
      funext w
      by_cases hw : time < a w.val
      · simp only [inbox, hstate w.val hw]
      · let e : Crossing G a time :=
          ⟨⟨(w.val,v), G.symm (port_adj G v w)⟩, Nat.le_of_not_gt hw, hv'⟩
        have hr := congrFun hrecord e
        have hinj : Function.Injective (fun m : Message => widen hbits (encode m)) :=
          (widen hbits).injective.comp encode.injective
        have hs := Option.map_injective hinj hr
        simpa only [record, inbox, e, reversePort] using hs
    simp only [eval, roundEval, heq, hinbox]
  | draw Coin finite random => exact False.elim hdet
  | seq first second ihfirst ihsecond =>
    have hfirstbits : first.maxBits ≤ width := (le_max_left _ _).trans hbits
    have hsecondbits : second.maxBits ≤ width := (le_max_right _ _).trans hbits
    have hfirst := ihfirst hdet.1 time hfirstbits left right lc.1 rc.1 hstate
      (congrArg Prod.fst hrecord)
    have hsecond := ihsecond hdet.2 (time + first.rounds) hsecondbits
      (first.eval G left lc.1) (first.eval G right rc.1) lc.2 rc.2 hfirst
      (congrArg Prod.snd hrecord)
    simpa only [rounds, eval, Nat.add_assoc] using hsecond

end
end Congest.CodingCut
