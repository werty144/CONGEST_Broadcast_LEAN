import Congest.MirrorProx

/-!
# Local dependence of the concrete optimization formulae

These theorems state exact invariance under changes outside a matrix row or
column support. Together with the graph's incidence-matrix interpretation they
justify which coordinates a node needs to exchange. They do not themselves
constitute a distributed-machine semantics or a round-count theorem.
-/

namespace Congest.Locality

open Finset
open CongestBroadcast.Optimization
open Congest.MirrorProx
open Congest.LocalSteps

noncomputable section

variable {ι V J : Type*} [Fintype ι] [Fintype V] [Fintype J]

def AgreeOnSupport (a : ι → ℝ) (x x' : ι → ℝ) : Prop :=
  ∀ i, a i ≠ 0 → x i = x' i

theorem weighted_sum_congr (a : ι → ℝ) (f : ℝ → ℝ) (x x' : ι → ℝ)
    (h : AgreeOnSupport a x x') :
    (∑ i, a i * f (x i)) = ∑ i, a i * f (x' i) := by
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : a i = 0
  · simp [ha]
  · rw [h i ha]

theorem abs_weighted_sum_congr (a : ι → ℝ) (f : ℝ → ℝ) (x x' : ι → ℝ)
    (h : AgreeOnSupport a x x') :
    (∑ i, |a i| * f (x i)) = ∑ i, |a i| * f (x' i) := by
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : a i = 0
  · simp [ha]
  · rw [h i ha]

/-- The primal block response at j uses only potentials incident to j. -/
theorem blockX_local (ν : ℝ) (U sx : J → ℝ) (A : V → J → ℝ)
    (y y' : V → ℝ) (j : J)
    (h : AgreeOnSupport (fun v => A v j) y y') :
    blockX ν U sx A y j = blockX ν U sx A y' j := by
  have hs := abs_weighted_sum_congr (fun v => A v j) (fun z => z ^ 2) y y' h
  unfold blockX X logX
  rw [hs]

/-- The dual block response at v uses only variables incident to v. -/
theorem blockY_local (sy : V → ℝ) (A : V → J → ℝ)
    (x x' : J → ℝ) (v : V)
    (h : AgreeOnSupport (A v) x x') :
    blockY sy A x v = blockY sy A x' v := by
  have hs := abs_weighted_sum_congr (A v) id x x' h
  simp only [id_eq] at hs
  unfold blockY
  rw [hs]

/-- A primal regularizer-gradient coordinate needs its own x coordinate and
its incident potentials. -/
theorem gradient_primal_local
    (ν : ℝ) (A : V → J → ℝ) (x x' : J → ℝ) (y y' : V → ℝ) (j : J)
    (hx : x j = x' j) (hy : AgreeOnSupport (fun v => A v j) y y') :
    primal (gradient ν A (pack x y)) j = primal (gradient ν A (pack x' y')) j := by
  rw [gradient_primal_eq_xGradient, gradient_primal_eq_xGradient]
  have hs := abs_weighted_sum_congr (fun v => A v j) (fun z => z ^ 2) y y' hy
  unfold xGradient
  rw [hs, hx]

/-- A dual regularizer-gradient coordinate needs its own potential and its
incident variables. -/
theorem gradient_dual_local
    (ν : ℝ) (A : V → J → ℝ) (x x' : J → ℝ) (y y' : V → ℝ) (v : V)
    (hx : AgreeOnSupport (A v) x x') (hy : y v = y' v) :
    dual (gradient ν A (pack x y)) v = dual (gradient ν A (pack x' y')) v := by
  rw [gradient_dual_eq, gradient_dual_eq]
  have hs := abs_weighted_sum_congr (A v) id x x' hx
  simp only [id_eq] at hs
  rw [hs, hy]

/-- A primal game-gradient coordinate uses the incident potentials only. -/
theorem gameGradient_primal_local
    (A : V → J → ℝ) (c x x' : J → ℝ) (y y' : V → ℝ) (j : J)
    (hy : AgreeOnSupport (fun v => A v j) y y') :
    primal (gameGradient A c (pack x y)) j = primal (gameGradient A c (pack x' y')) j := by
  have hs := weighted_sum_congr (fun v => A v j) id y y' hy
  simp only [id_eq] at hs
  simp only [gameGradient, primal_pack, dual_pack, Pi.add_apply, transposeVec]
  rw [hs]

/-- A dual game-gradient coordinate uses the incident variables only. -/
theorem gameGradient_dual_local
    (A : V → J → ℝ) (c x x' : J → ℝ) (y y' : V → ℝ) (v : V)
    (hx : AgreeOnSupport (A v) x x') :
    dual (gameGradient A c (pack x y)) v = dual (gameGradient A c (pack x' y')) v := by
  have hs := weighted_sum_congr (A v) id x x' hx
  simp only [id_eq] at hs
  simp only [gameGradient, primal_pack, dual_pack, Pi.neg_apply, matVec]
  rw [hs]

/-- The actual mirror-prox signal. -/
def signal (ν : ℝ) (A : V → J → ℝ) (c : J → ℝ) (w z : State J V) : State J V :=
  gradient ν A w - gameGradient A c z

/-- Local dependence of a primal signal coordinate, including both iterates. -/
theorem signal_primal_local
    (ν : ℝ) (A : V → J → ℝ) (c x x' z z' : J → ℝ)
    (y y' q q' : V → ℝ) (j : J)
    (hx : x j = x' j)
    (hy : AgreeOnSupport (fun v => A v j) y y')
    (hq : AgreeOnSupport (fun v => A v j) q q') :
    primal (signal ν A c (pack x y) (pack z q)) j =
      primal (signal ν A c (pack x' y') (pack z' q')) j := by
  simp only [signal, primal_sub, Pi.sub_apply]
  rw [gradient_primal_local ν A x x' y y' j hx hy,
    gameGradient_primal_local A c z z' q q' j hq]

/-- Local dependence of a dual signal coordinate, including both iterates. -/
theorem signal_dual_local
    (ν : ℝ) (A : V → J → ℝ) (c x x' z z' : J → ℝ)
    (y y' q q' : V → ℝ) (v : V)
    (hx : AgreeOnSupport (A v) x x') (hy : y v = y' v)
    (hz : AgreeOnSupport (A v) z z') :
    dual (signal ν A c (pack x y) (pack z q)) v =
      dual (signal ν A c (pack x' y') (pack z' q')) v := by
  simp only [signal, dual_sub, Pi.sub_apply]
  rw [gradient_dual_local ν A x x' y y' v hx hy,
    gameGradient_dual_local A c z z' q q' v hz]

end
end Congest.Locality
