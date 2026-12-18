import Congest.LocalCoinRestriction
import Congest.NetworkRefinement

/-!
# Resident-only private coins throughout the whole walk program

The token-indexed arrays used in the finite coupling proof need not be
allocated by a node. This file removes every unused coin from the observable
law, including arbitrary future local programs and every sampling batch.
-/

namespace Congest.LocalTokenRandom

open Sampling NetworkProgram NetworkProgram.Program Finset LocalRandomness

noncomputable section
universe u
variable {Id Token : Type u} [Fintype Id] [LinearOrder Id]
  [Fintype Token] [LinearOrder Token]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

/-- Proof-side indexing of precisely the private coin requests present in
node memories. The product is the independent product of those local sets. -/
abbrev ResidentPairs (state : Global G (Frame Id Token)) :=
  {p : Id × Token // p.2 ∈ (state p.1).walk.resident}

def residentLaw (state : Global G (Frame Id Token)) :
    Distribution (ResidentPairs G state → Option Id) :=
  Distribution.independent (fun p => (state p.val.1).policy)

def residentUpdate (state : Global G (Frame Id Token))
    (coins : ResidentPairs G state → Option Id) : Global G (Frame Id Token) := fun v =>
  choose.update (view G v) (state v)
    (extendResident (state v) (fun i => coins ⟨(v,i.val),i.property⟩))

theorem resident_law (state : Global G (Frame Id Token)) :
    ((draw (Id := Id) (Token := Token)).law G state).map
      (fun coins (p : ResidentPairs G state) => coins p.val.1 p.val.2) = residentLaw G state := by
  have hu := ProbabilityRestriction.independent_uncurry
    (fun v (_ : Token) => (state v).policy)
  have hr := ProbabilityRestriction.independent_restrict
    (fun p : Id × Token => (state p.1).policy)
    (Subtype.val : ResidentPairs G state → Id × Token) Subtype.val_injective
  change ((Distribution.independent (fun v => Distribution.independent (fun _ : Token => (state v).policy))).map
    (fun coins (p : ResidentPairs G state) => coins p.val.1 p.val.2)) = _
  rw [← map_map (Distribution.independent (fun v => Distribution.independent
    (fun _ : Token => (state v).policy)))
    (fun coins (p : Id × Token) => coins p.1 p.2)
    (fun coins (p : ResidentPairs G state) => coins p.val),hu,hr]
  rfl

theorem resident_update_eq (state : Global G (Frame Id Token)) (coins : Id → Token → Option Id) :
    (draw (Id := Id) (Token := Token)).eval G state coins =
      residentUpdate G state (fun p => coins p.val.1 p.val.2) := by
  funext v
  apply choose_local
  intro i hi
  simp only [extendResident,dif_pos hi]

/-- Equality for every observable of the entire network memory, not only
single-token destinations. Nonresident IDs are never queried. -/
theorem draw_resident_expect (state : Global G (Frame Id Token))
    (f : Global G (Frame Id Token) → ℝ) :
    (draw (Id := Id) (Token := Token)).expect G state f =
      (residentLaw G state).expect (fun coins => f (residentUpdate G state coins)) := by
  have h := Distribution.expect_map ((draw (Id := Id) (Token := Token)).law G state)
    (fun coins (p : ResidentPairs G state) => coins p.val.1 p.val.2)
    (fun coins => f (residentUpdate G state coins))
  rw [resident_law] at h
  unfold Program.expect
  simp_rw [resident_update_eq]
  exact h.symm

/-- Resident-only coins remain equivalent under every later local program.
The continuation may contain exchanges, private randomness and any number
of subsequent phases. -/
theorem draw_seq_resident_expect {T : View Id → Type u}
    (continuation : Program Id (Frame Id Token) T)
    (state : Global G (Frame Id Token)) (f : Global G T → ℝ) :
    ((draw (Id := Id) (Token := Token)).seq continuation).expect G state f =
      (residentLaw G state).expect (fun coins =>
        continuation.expect G (residentUpdate G state coins) f) := by
  rw [expect_seq,draw_resident_expect]

/-- Iterated local resident-only sampling semantics. The deterministic
message batches are exactly those of the implemented walk program. -/
def residentRunExpect (B bits : ℕ) (encode : Token ↪ Fin (2^bits)) :
    ℕ → Global G (Frame Id Token) → (Global G (Frame Id Token) → ℝ) → ℝ
  | 0, state, f => f state
  | T+1, state, f => residentRunExpect B bits encode T state (fun middle =>
      (residentLaw G middle).expect (fun coins =>
        (move B bits encode).expect G (residentUpdate G middle coins) f))

/-- Every actual sampling batch can use precisely the resident private
coins. The full finite-array program and the resident-only process have the
same final observable law, for all horizons and all initial node memories. -/
theorem run_resident_expect (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (state : Global G (Frame Id Token)) (f : Global G (Frame Id Token) → ℝ) :
    (run B bits T encode).expect G state f = residentRunExpect G B bits encode T state f := by
  induction T generalizing f with
  | zero =>
      change (Distribution.pure PUnit.unit).expect (fun _ => f state) = _
      rw [Distribution.expect_const]
      rfl
  | succ T ih =>
      change ((run B bits T encode).seq (body B bits encode)).expect G state f = _
      rw [expect_seq]
      simp only [body,draw_seq_resident_expect]
      exact ih _

/-- The whole resident-only walk process is interchangeable before any
continuation. This is the operational composition needed by the phase and
outer-program correctness proofs. -/
theorem run_seq_resident_expect {S : View Id → Type u}
    (B bits T : ℕ) (encode : Token ↪ Fin (2^bits))
    (continuation : Program Id (Frame Id Token) S)
    (state : Global G (Frame Id Token)) (f : Global G S → ℝ) :
    ((run B bits T encode).seq continuation).expect G state f =
      residentRunExpect G B bits encode T state (fun middle => continuation.expect G middle f) := by
  rw [expect_seq,run_resident_expect]

end
end Congest.LocalTokenRandom
