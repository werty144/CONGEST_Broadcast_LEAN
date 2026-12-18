import Congest.CodingCutSlots

/-!
# A coding lower bound from finite transcript counting

The competitor is the actual deterministic program in `Benchmark.Admissible`.
The proof allows arbitrary memories and encoded messages, and counts silence
as an additional symbol. No theorem about network coding is assumed.
-/

namespace Congest.CodingCut

open NetworkProgram NetworkProgram.Program
open scoped BigOperators
noncomputable section
universe u

variable {V : Type u} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem information_bound_for_labels (source target : V) (k bits width H : ℕ)
    (hadmissible : Benchmark.Admissible G source k bits width H)
    (a : V → ℕ) (ha : TemporalCuts.Valid source target H a) :
    k * bits ≤ (width + 1) * TemporalCuts.capacity G a := by
  classical
  obtain ⟨S,T,init,decode,code,hdet,hrounds,hbits,hcorrect⟩ := hadmissible
  let choices : code.Choices := Classical.choice (Benchmark.deterministic_choices code hdet)
  let transcript : (Fin k → Fin (2^bits)) → Record G code a 0 width :=
    fun payload => record G code a 0 width hbits
      (Benchmark.initialState G source init payload) choices
  have hinjective : Function.Injective transcript := by
    intro left right hrecord
    have hstate : Agree G a 0 (Benchmark.initialState G source init left)
        (Benchmark.initialState G source init right) := by
      intro v hv
      have hne : v ≠ source := by
        intro heq
        subst v
        rw [ha.2.1] at hv
        omega
      simp only [Benchmark.initialState,if_neg hne]
    have hagree := eval_agree_of_record_eq G code hdet a 0 width hbits
      (Benchmark.initialState G source init left)
      (Benchmark.initialState G source init right) choices choices hstate hrecord
    have hfinal := hagree target (by rw [ha.2.2]; omega)
    funext packet
    have hl := hcorrect left choices target packet
    have hr := hcorrect right choices target packet
    rw [hfinal] at hl
    exact Option.some.inj (hl.symm.trans hr)
  have hcard := Fintype.card_le_of_injective transcript hinjective
  rw [card_record] at hcard
  have hcard' : (2^bits)^k ≤ (2^width+1)^(slots G code a 0) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using hcard
  have halphabet : 2^width + 1 ≤ 2^(width+1) := by
    have hpositive : 1 ≤ 2^width := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega
  have hcount : 2^(bits*k) ≤ 2^((width+1)*TemporalCuts.capacity G a) := by
    calc
      2^(bits*k) = (2^bits)^k := pow_mul 2 bits k
      _ ≤ (2^width+1)^(slots G code a 0) := hcard'
      _ ≤ (2^(width+1))^(slots G code a 0) := pow_le_pow_left' halphabet _
      _ = 2^((width+1)*(slots G code a 0)) := (pow_mul _ _ _).symm
      _ ≤ 2^((width+1)*TemporalCuts.capacity G a) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
          (slots_le_capacity G code a H hrounds ha.1))
  have hexponents := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcount
  simpa only [Nat.mul_comm k bits] using hexponents

theorem information_bound (source target : V) (k bits width H : ℕ)
    (hadmissible : Benchmark.Admissible G source k bits width H)
    (hne : target ≠ source) :
    k * bits ≤ (width+1) * TemporalCuts.cut G source target H := by
  obtain ⟨a,ha,heq⟩ := TemporalCuts.cut_attained G source target H (Ne.symm hne)
  simpa only [heq] using
    information_bound_for_labels G source target k bits width H hadmissible a ha

theorem tau_le_of_admissible (source : V) (k bits width H q : ℕ)
    (hpositive : 0 < bits) (hratio : width+1 ≤ q*bits)
    (hadmissible : Benchmark.Admissible G source k bits width H) :
    TemporalCuts.tau G source k ≤ q*H := by
  apply TemporalCuts.tau_le
  intro target hne
  have hinformation := information_bound G source target k bits width H hadmissible hne
  have hmult : k*bits ≤ (q*TemporalCuts.cut G source target H)*bits := by
    calc
      k*bits ≤ (width+1)*TemporalCuts.cut G source target H := hinformation
      _ ≤ (q*bits)*TemporalCuts.cut G source target H :=
        Nat.mul_le_mul_right _ hratio
      _ = (q*TemporalCuts.cut G source target H)*bits := by ac_rfl
  exact (Nat.le_of_mul_le_mul_right hmult hpositive).trans
    (TemporalCuts.cut_dilate G source target H q (Ne.symm hne))

theorem fixed_width_ratio (coefficient lowerFactor logarithm bits : ℕ)
    (hlower : logarithm ≤ lowerFactor*bits) (hpositive : 0 < bits) :
    coefficient*logarithm+1 ≤ (coefficient*lowerFactor+1)*bits := by
  have hone : 1 ≤ bits := hpositive
  calc
    coefficient*logarithm+1 ≤ coefficient*(lowerFactor*bits)+bits :=
      Nat.add_le_add (Nat.mul_le_mul_left coefficient hlower) hone
    _ = (coefficient*lowerFactor+1)*bits := by
      simp [Nat.add_mul,Nat.mul_assoc]

theorem tau_le_fixed_width (source : V) (k bits coefficient lowerFactor logarithm H : ℕ)
    (hlower : logarithm ≤ lowerFactor*bits) (hpositive : 0 < bits)
    (hadmissible : Benchmark.Admissible G source k bits (coefficient*logarithm) H) :
    TemporalCuts.tau G source k ≤ (coefficient*lowerFactor+1)*H :=
  tau_le_of_admissible G source k bits (coefficient*logarithm) H
    (coefficient*lowerFactor+1) hpositive
    (fixed_width_ratio coefficient lowerFactor logarithm bits hlower hpositive) hadmissible

end
end Congest.CodingCut
