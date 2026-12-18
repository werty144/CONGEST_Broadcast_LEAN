import Congest.Parameters
import Congest.HierarchyKernel

/-!
The initial guess, path horizon and per-origin trial count, including all
integer ceiling-division bounds needed by the optimizer. The graph geometry
enters through the BFS radius and source degree.
-/

namespace Congest.RunParameters

structure Data where
  n : ℕ
  R : ℕ
  k : ℕ
  degree : ℕ
  n_large : 2 ≤ n
  radius_pos : 0 < R
  radius_bound : R ≤ n-1
  packets_pos : 0 < k
  degree_pos : 0 < degree
  degree_bound : degree ≤ n-1

namespace Data

def initial (d : Data) : ℕ := max d.R (d.k ⌈/⌉ d.degree)
def horizon (d : Data) (guess : ℕ) : ℕ := 4*min guess (d.n-1)
def trials (d : Data) (guess : ℕ) : ℕ := d.k ⌈/⌉ guess
def fallback (d : Data) : ℕ := d.R+d.k

theorem initial_pos (d : Data) : 0 < d.initial :=
  d.radius_pos.trans_le (le_max_left _ _)

theorem initial_le_fallback (d : Data) : d.initial < d.fallback := by
  have hk : d.k ⌈/⌉ d.degree ≤ d.k := by
    apply (ceilDiv_le_iff_le_mul d.degree_pos).mpr
    have hd : 1 ≤ d.degree := d.degree_pos
    nlinarith
  have hR := d.radius_pos
  have hK := d.packets_pos
  unfold initial fallback
  omega

theorem guess_pos (d : Data) {g : ℕ} (hg : d.initial ≤ g) : 0 < g :=
  d.initial_pos.trans_le hg

theorem radius_le_guess (d : Data) {g : ℕ} (hg : d.initial ≤ g) : d.R ≤ g :=
  (le_max_left _ _).trans hg

theorem trials_pos (d : Data) {g : ℕ} (hg : d.initial ≤ g) : 0 < d.trials g := by
  by_contra h
  have hz : d.k ⌈/⌉ g ≤ 0 := Nat.le_zero.mpr (Nat.eq_zero_of_not_pos h)
  have hh := (ceilDiv_le_iff_le_mul (d.guess_pos hg)).mp hz
  have hk := d.packets_pos
  simp only [Nat.mul_zero] at hh
  omega

theorem trials_le_degree (d : Data) {g : ℕ} (hg : d.initial ≤ g) : d.trials g ≤ d.degree := by
  have hh : d.k ⌈/⌉ d.degree ≤ g := (le_max_right _ _).trans hg
  have hk := (ceilDiv_le_iff_le_mul d.degree_pos).mp hh
  apply (ceilDiv_le_iff_le_mul (d.guess_pos hg)).mpr
  simpa only [Nat.mul_comm] using hk

theorem trials_le_vertices (d : Data) {g : ℕ} (hg : d.initial ≤ g) : d.trials g ≤ d.n :=
  (d.trials_le_degree hg).trans (d.degree_bound.trans (Nat.sub_le _ _))

theorem packets_le_trials_mul_guess (d : Data) {g : ℕ} (hg : d.initial ≤ g) :
    d.k ≤ d.trials g*g := by
  have hh := (ceilDiv_le_iff_le_mul (d.guess_pos hg)).mp (le_refl (d.k ⌈/⌉ g))
  simpa only [Nat.mul_comm] using hh

theorem radius_le_horizon (d : Data) {g : ℕ} (hg : d.initial ≤ g) : d.R ≤ d.horizon g := by
  have hh : d.R ≤ min g (d.n-1) := le_min (d.radius_le_guess hg) d.radius_bound
  unfold horizon
  omega

theorem horizon_pos (d : Data) {g : ℕ} (hg : d.initial ≤ g) : 0 < d.horizon g :=
  d.radius_pos.trans_le (d.radius_le_horizon hg)

theorem horizon_le_guess (d : Data) (g : ℕ) : d.horizon g ≤ 4*g :=
  Nat.mul_le_mul_left 4 (Nat.min_le_left _ _)

theorem horizon_le_vertices (d : Data) (g : ℕ) : d.horizon g ≤ 4*d.n :=
  Nat.mul_le_mul_left 4 ((Nat.min_le_right _ _).trans (Nat.sub_le _ _))

theorem attempt_budget (d : Data) (a : ℕ) {g : ℕ} (hg : d.initial ≤ g) :
    Parameters.attemptRounds a d.n d.R (d.horizon g) g ≤ Parameters.budget a d.n*g :=
  Parameters.attemptRounds_le d.n_large (d.horizon_pos hg) (d.radius_le_horizon hg)
    (d.radius_le_guess hg) (d.horizon_le_guess g)

/-- The actual mathematical hierarchy configuration for one guess. -/
noncomputable def setup {V : Type*} [Fintype V] (d : Data)
    (G : SimpleGraph V) (source : V) (hsize : Fintype.card V = d.n)
    (hneighbors : ∀ v : V, ∃ u, G.Adj v u) (g : ℕ) (hg : d.initial ≤ g) :
    HierarchyKernel.Setup V where
  graph := G
  source := source
  r := d.trials g
  H := d.horizon g
  cap := Parameters.cap d.n
  vertices_ge_two := hsize.symm ▸ d.n_large
  r_pos := d.trials_pos hg
  r_le_vertices := hsize.symm ▸ d.trials_le_vertices hg
  H_pos := d.horizon_pos hg
  neighbors := hneighbors
  cap_large := by
    rw [hsize]
    exact Parameters.cap_ge_log (by have := d.n_large; omega)

end Data
end Congest.RunParameters
