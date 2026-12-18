import Congest.RationalGrids
import Congest.CertifiedTrace
import Congest.Parameters

/-!
# A terminating rational implementation of the proximal iterations

The program state and every transmitted coordinate are rational grid points.
The proof interprets this program in the real optimization problem. Local
evaluation uses rational logarithm approximation, rational comparison, finite
search, and rational arithmetic.
-/

namespace Congest.ComputableSteps

open Finset Real
open CongestBroadcast.Optimization
open MirrorProx LocalSteps

variable {V J : Type*} [Fintype V] [Fintype J]

/-- Rational problem data and the structural matrix bounds proved for the
network matrix in the graph specialization. -/
structure Problem (V J : Type*) [Fintype V] [Fintype J] where
  n : ℕ
  large : 2 ≤ n
  A : V → J → ℚ
  c : J → ℚ
  U : J → ℚ
  lower : ∀ j, 1 ≤ U j
  upper : ∀ j, U j ≤ 4 * n
  column_pos : ∀ j, 0 < ∑ v, |A v j|
  row_pos : ∀ v, 0 < ∑ j, |A v j|
  column_bound : ∀ j, (∑ v, |A v j|) ≤ 2
  row_bound : ∀ v, (∑ j, |A v j|) ≤ 2 * n

namespace Problem

theorem n_pos (P : Problem V J) : 0 < P.n := by have := P.large; omega

def grid (P : Problem V J) (j : J) : FiniteEvaluation.LogGrid :=
  RationalGrids.grid P.n P.n_pos (P.U j) (P.lower j) (P.upper j)

noncomputable def realA (P : Problem V J) (v : V) (j : J) : ℝ := P.A v j
noncomputable def realc (P : Problem V J) (j : J) : ℝ := P.c j
noncomputable def realU (P : Problem V J) (j : J) : ℝ := P.U j

theorem column_pos_real (P : Problem V J) (j : J) : 0 < ∑ v, |P.realA v j| := by
  dsimp [realA]
  exact_mod_cast P.column_pos j

theorem row_pos_real (P : Problem V J) (v : V) : 0 < ∑ j, |P.realA v j| := by
  dsimp [realA]
  exact_mod_cast P.row_pos v

theorem column_bound_real (P : Problem V J) (j : J) : (∑ v, |P.realA v j|) ≤ 2 := by
  dsimp [realA]
  exact_mod_cast P.column_bound j

theorem row_bound_real (P : Problem V J) (v : V) : (∑ j, |P.realA v j|) ≤ 2 * (P.n : ℝ) := by
  dsimp [realA]
  exact_mod_cast P.row_bound v

theorem lower_real (P : Problem V J) (j : J) : Grids.nu P.n ≤ P.realU j := by
  have hu : (1 : ℝ) ≤ P.realU j := by dsimp [realU]; exact_mod_cast P.lower j
  have hnu := RationalGrids.floor_le_small P.n_pos
  linarith

theorem upper_real (P : Problem V J) (j : J) : P.realU j ≤ 4 * (P.n : ℝ) := by
  dsimp [realU]
  exact_mod_cast P.upper j

end Problem

/-- Feasible rational program states carry erased domain certificates. -/
structure QState (P : Problem V J) where
  x : J → ℚ
  y : V → ℚ
  x_mem : ∀ j, RationalGrids.nu P.n ≤ x j ∧ x j ≤ P.U j
  y_mem : ∀ v, |y v| ≤ 1

namespace QState

theorem x_pos {P : Problem V J} (w : QState P) (j : J) : 0 < w.x j :=
  (RationalGrids.nu_pos P.n_pos).trans_le (w.x_mem j).1

noncomputable def real {P : Problem V J} (w : QState P) : MirrorProx.State J V :=
  pack (fun j => (w.x j : ℝ)) (fun v => (w.y v : ℝ))

theorem feasible {P : Problem V J} (w : QState P) : w.real ∈ box (Grids.nu P.n) P.realU := by
  constructor
  · intro j
    have h := w.x_mem j
    have h' : (RationalGrids.nu P.n : ℝ) ≤ (w.x j : ℝ) ∧ (w.x j : ℝ) ≤ (P.U j : ℝ) := by
      exact_mod_cast h
    simpa only [RationalGrids.cast_nu] using h'
  · intro v
    change |(w.y v : ℝ)| ≤ 1
    exact_mod_cast w.y_mem v

def initial (P : Problem V J) : QState P where
  x := fun _ => RationalGrids.nu P.n
  y := fun _ => 0
  x_mem j := by
    refine ⟨le_rfl, ?_⟩
    have h : (RationalGrids.nu P.n : ℝ) ≤ (P.U j : ℝ) := by
      rw [RationalGrids.cast_nu]
      exact P.lower_real j
    exact_mod_cast h
  y_mem _ := by norm_num

end QState

def qGradX (P : Problem V J) (query : QState P) (j : J) : ℚ :=
  (∑ v, P.A v j * query.y v) + P.c j

def qSignalY (P : Problem V J) (base query : QState P) (v : V) : ℚ :=
  6 * (∑ j, |P.A v j| * base.x j) * base.y v + ∑ j, P.A v j * query.x j

def offset (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) : ℚ :=
  (3 * (∑ v, |P.A v j| * (base.y v) ^ 2) - qGradX P query j -
    3 * (∑ v, |P.A v j| * (y v) ^ 2)) / (96 * ∑ v, |P.A v j|)

def nextX (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) : ℚ :=
  (P.grid j).response (base.x j) (offset P base query y j) (base.x_pos j)

def rawY (P : Problem V J) (base query : QState P) (x : J → ℚ) (v : V) : ℚ :=
  qSignalY P base query v / (6 * ∑ j, |P.A v j| * x j)

def nextY (P : Problem V J) (base query : QState P) (x : J → ℚ) (v : V) : ℚ :=
  RationalGrids.dualRound P.n (rawY P base query x v)

def iterates (P : Problem V J) (base query : QState P) : ℕ → V → ℚ
  | 0 => fun _ => 0
  | t + 1 => nextY P base query (nextX P base query (iterates P base query t))

theorem nextX_mem (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) :
    RationalGrids.nu P.n ≤ nextX P base query y j ∧ nextX P base query y j ≤ P.U j :=
  (P.grid j).response_mem _ _ _

theorem iterates_mem (P : Problem V J) (base query : QState P) (t : ℕ) (v : V) :
    |iterates P base query t v| ≤ 1 := by
  cases t with
  | zero => simp [iterates]
  | succ t => exact RationalGrids.dualRound_mem P.n_pos _

def output (P : Problem V J) (base query : QState P) (t : ℕ) : QState P where
  x := nextX P base query (iterates P base query t)
  y := iterates P base query (t + 1)
  x_mem := nextX_mem P base query _
  y_mem := iterates_mem P base query (t + 1)

noncomputable def signal (P : Problem V J) (base query : QState P) : MirrorProx.State J V :=
  gradient (Grids.nu P.n) P.realA base.real - gameGradient P.realA P.realc query.real

theorem qGradX_cast (P : Problem V J) (query : QState P) (j : J) :
    (qGradX P query j : ℝ) = primal (gameGradient P.realA P.realc query.real) j := by
  simp only [qGradX, gameGradient, QState.real, primal_pack, dual_pack,
    Pi.add_apply, transposeVec, Problem.realA, Problem.realc]
  push_cast
  rfl

theorem qSignalY_cast (P : Problem V J) (base query : QState P) (v : V) :
    (qSignalY P base query v : ℝ) = dual (signal P base query) v := by
  simp only [signal, dual_sub, Pi.sub_apply, QState.real, gradient_dual_eq, gameGradient,
    primal_pack, dual_pack, Pi.neg_apply, matVec, qSignalY, Problem.realA]
  push_cast
  ring

/-- Cancellation of the base logarithm in the primal signal leaves exactly
one logarithm of a positive rational plus a rational offset. -/
theorem logX_identity (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) :
    logX (Grids.nu P.n) (P.realU j) (primal (signal P base query) j)
      (fun v => |P.realA v j|) (fun v => (y v : ℝ)) =
    LocalSteps.clip (log (Grids.nu P.n)) (log (P.realU j))
      (log (base.x j : ℝ) + (offset P base query y j : ℝ)) := by
  unfold logX
  congr 1
  simp only [signal, primal_sub, Pi.sub_apply]
  rw [← qGradX_cast]
  simp only [QState.real, gradient_primal_eq_xGradient, xGradient, offset, Problem.realA]
  push_cast
  have hweight : (∑ v, |(P.A v j : ℝ)|) ≠ 0 := ne_of_gt (P.column_pos_real j)
  field_simp
  <;> ring

theorem blockX_identity (P : Problem V J) (base query : QState P) (y : V → ℚ) (j : J) :
    blockX (Grids.nu P.n) P.realU (primal (signal P base query)) P.realA
      (fun v => (y v : ℝ)) j =
      exp (LocalSteps.clip (log ((P.grid j).a : ℝ)) (log ((P.grid j).b : ℝ))
        (log (base.x j : ℝ) + (offset P base query y j : ℝ))) := by
  unfold blockX X
  rw [logX_identity]
  simp only [Problem.grid, RationalGrids.grid, RationalGrids.cast_nu, Problem.realU]

theorem rawY_cast (P : Problem V J) (base query : QState P) (x : J → ℚ) (v : V) :
    (rawY P base query x v : ℝ) =
      dual (signal P base query) v / (6 * ∑ j, |P.realA v j| * (x j : ℝ)) := by
  unfold rawY
  push_cast
  rw [qSignalY_cast]
  rfl

/-- The actual executable rational iteration supplies every field of the
analytic trace certificate. -/
noncomputable def trace (P : Problem V J) (base query : QState P) :
    CertifiedTrace.Trace (Grids.nu P.n) (Grids.rho P.n) P.realU
      (primal (signal P base query)) (dual (signal P base query)) P.realA where
  x t j := (nextX P base query (iterates P base query t) j : ℝ)
  y t v := (iterates P base query t v : ℝ)
  y_zero := by ext v; simp [iterates]
  x_mem t j := by
    have h := nextX_mem P base query (iterates P base query t) j
    have h' : (RationalGrids.nu P.n : ℝ) ≤ (nextX P base query (iterates P base query t) j : ℝ) ∧
        (nextX P base query (iterates P base query t) j : ℝ) ≤ (P.U j : ℝ) := by exact_mod_cast h
    simpa only [RationalGrids.cast_nu] using h'
  y_mem t v := by exact_mod_cast iterates_mem P base query t v
  x_error t j := by
    rw [blockX_identity, Real.log_exp]
    have h := (P.grid j).response_error (base.x j)
      (offset P base query (iterates P base query t) j) (base.x_pos j)
    simpa only [nextX, Problem.grid, RationalGrids.grid, RationalGrids.cast_rho] using h
  y_error t v := by
    have h := RationalGrids.dualRound_error P.n_pos
      (rawY P base query (nextX P base query (iterates P base query t)) v)
    rw [rawY_cast] at h
    exact h
  x_left t j h := by
    rw [blockX_identity] at h
    have h' := (P.grid j).response_left_of_exp (base.x j)
      (offset P base query (iterates P base query t) j) (base.x_pos j)
      (by simpa only [Problem.grid, RationalGrids.grid, RationalGrids.cast_nu] using h)
    change ((P.grid j).response _ _ _ : ℝ) = _
    rw [h']
    exact RationalGrids.cast_nu P.n
  x_right t j h := by
    rw [blockX_identity] at h
    have h' := (P.grid j).response_right_of_exp (base.x j)
      (offset P base query (iterates P base query t) j) (base.x_pos j) h
    change ((P.grid j).response _ _ _ : ℝ) = _
    rw [h']
    rfl
  y_left t v h := by
    apply RationalGrids.dualRound_left
    rw [rawY_cast]
    exact h
  y_right t v h := by
    apply RationalGrids.dualRound_right P.n_pos
    rw [rawY_cast]
    exact h

noncomputable def stepCertificate (P : Problem V J) (base query : QState P) :
    AccurateSteps.StepResult (Grids.nu P.n) (P.n : ℝ) P.realA P.realU base.real
      (gameGradient P.realA P.realc query.real) :=
  CertifiedTrace.stepResult (trace P base query)
    (Grids.nu_pos P.n_pos) (by exact_mod_cast P.n_pos) rfl P.lower_real P.upper_real
    P.column_pos_real P.row_pos_real P.column_bound_real P.row_bound_real
    (AccurateSteps.tailExponent P.n) (AccurateSteps.geometric_tail (by have := P.large; omega))
    base.real (gameGradient P.realA P.realc query.real)
    (by funext i; cases i <;> rfl)

/-- The actual local proximal step. Every operation returning data is
computable; analytic certificates are separate erased proofs. -/
def step (P : Problem V J) (base query : QState P) : QState P :=
  output P base query (Nat.clog 2 P.n + 5)

theorem stepCertificate_point (P : Problem V J) (base query : QState P) :
    (stepCertificate P base query).point = (step P base query).real := rfl

def fullIterates (P : Problem V J) : ℕ → QState P
  | 0 => QState.initial P
  | t + 1 =>
    let w := fullIterates P t
    let z := step P w w
    step P w z

def halfIterate (P : Problem V J) (t : ℕ) : QState P :=
  step P (fullIterates P t) (fullIterates P t)

/-- An actual Mirror-Prox Run obtained from a terminating rational program,
with a user-specified integer number of outer iterations. -/
noncomputable def run (P : Problem V J) (N : ℕ) :
    Pseudoflow.Run (Grids.nu P.n) (P.n : ℝ) P.realA P.realc P.realU N where
  w t := (fullIterates P t).real
  z t := (halfIterate P t).real
  e t := (stepCertificate P (fullIterates P t) (fullIterates P t)).error
  e' t := (stepCertificate P (fullIterates P t) (halfIterate P t)).error
  feasible_w t _ := (fullIterates P t).feasible
  feasible_z t _ := (halfIterate P t).feasible
  initial := by
    ext i
    cases i <;> simp [fullIterates, QState.initial, QState.real, pack, RationalGrids.cast_nu]
  error_e t _ := (stepCertificate P (fullIterates P t) (fullIterates P t)).accurate
  error_e' t _ := (stepCertificate P (fullIterates P t) (halfIterate P t)).accurate
  first t _ := (stepCertificate P (fullIterates P t) (fullIterates P t)).minimizes
  second t _ := (stepCertificate P (fullIterates P t) (halfIterate P t)).minimizes

/-- Rational averaging and final downward rounding are also executable. -/
def averageX (P : Problem V J) (N : ℕ) (j : J) : ℚ :=
  (∑ t ∈ range N, (halfIterate P t).x j) / (N : ℚ)

def outputDelta (n : ℕ) : ℚ := 1 / (1024 * (n : ℚ) ^ 4)

def optimize (P : Problem V J) (H : ℕ) (j : J) : ℚ :=
  let x := averageX P (Parameters.iterations P.n H) j
  outputDelta P.n * (Int.floor (x / outputDelta P.n) : ℚ)

theorem averageX_cast (P : Problem V J) (N : ℕ) (j : J) :
    (averageX P N j : ℝ) = primal (run P N).average j := by
  simp only [averageX, Pseudoflow.Run.average, mean, primal, run, QState.real, pack]
  push_cast
  rfl

theorem optimize_cast (P : Problem V J) (H : ℕ) (j : J) :
    (optimize P H j : ℝ) = Pseudoflow.rounded (P.n : ℝ)
      (primal (run P (Parameters.iterations P.n H)).average) j := by
  have hd : (outputDelta P.n : ℝ) = Pseudoflow.delta (P.n : ℝ) := by
    unfold outputDelta Pseudoflow.delta
    push_cast
    rfl
  unfold optimize Pseudoflow.rounded
  push_cast
  rw [hd]
  have hx := averageX_cast P (Parameters.iterations P.n H) j
  rw [← hx]
  have hratio : ((averageX P (Parameters.iterations P.n H) j / outputDelta P.n : ℚ) : ℝ) =
      (averageX P (Parameters.iterations P.n H) j : ℝ) / Pseudoflow.delta (P.n : ℝ) := by
    push_cast
    rw [hd]
  rw [← hratio, Rat.floor_cast]

theorem optimize_objective (P : Problem V J) (H : ℕ) (hH : 0 < H) {X : ℝ} (hX : 1 ≤ X)
    (hcost : ∀ j, |P.realc j| ≤ 1)
    (hJ : (Fintype.card J : ℝ) ≤ (P.n : ℝ)^2) (hV : (Fintype.card V : ℝ) ≤ P.n)
    (xstar : J → ℕ) (hstar : ∀ j, (xstar j : ℝ) ≤ P.realU j)
    (hmass : (∑ j, (xstar j : ℝ)) ≤ ((H : ℝ) + 1) * X)
    (hcomparator : objective P.realA P.realc (fun j => (xstar j : ℝ)) ≤ -(3 * X / 8)) :
    objective P.realA P.realc (fun j => (optimize P H j : ℝ)) ≤ -X / 4 := by
  simp only [optimize_cast]
  have hnR : (2 : ℝ) ≤ P.n := by exact_mod_cast P.large
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hUlow : ∀ j, 1 ≤ P.realU j := by intro j; dsimp [Problem.realU]; exact_mod_cast P.lower j
  exact Pseudoflow.local_pseudoflow_bound hnR hHR hX P.realA P.realc P.realU
    hUlow P.upper_real P.column_bound_real hcost hJ hV
    (Parameters.iterations P.n H) (Parameters.iterations_pos P.large hH)
    (Parameters.iterations_ge_log P.n_pos) (run P (Parameters.iterations P.n H))
    xstar hstar hmass hcomparator

theorem optimize_feasible (P : Problem V J) (H : ℕ) (hH : 0 < H) (j : J) :
    0 ≤ optimize P H j ∧ optimize P H j ≤ P.U j := by
  have hnR : (2 : ℝ) ≤ P.n := by exact_mod_cast P.large
  have h := Pseudoflow.rounded_feasible hnR (run P (Parameters.iterations P.n H))
    (Parameters.iterations_pos P.large hH) j
  rw [← optimize_cast] at h
  dsimp [Problem.realU] at h
  exact_mod_cast h

end Congest.ComputableSteps
