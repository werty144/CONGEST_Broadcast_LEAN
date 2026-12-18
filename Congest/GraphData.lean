import Congest.Runtime
import Congest.Hierarchy
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
Canonical graph parameters for the theorem, and the zero-round singleton
case. A standard BFS primitive computes these quantities; the definitions
here specify precisely what that primitive must return.
-/

namespace Congest.GraphData

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

def radius (G : SimpleGraph V) (source : V) : ℕ := Finset.univ.sup (G.dist source)

theorem dist_le_radius (G : SimpleGraph V) (source v : V) : G.dist source v ≤ radius G source :=
  Finset.le_sup (Finset.mem_univ v)

theorem dist_le_card_pred (G : SimpleGraph V) (hG : G.Connected) (u v : V) :
    G.dist u v ≤ Fintype.card V-1 := by
  obtain ⟨p,hp,hlen⟩ := hG.exists_path_of_dist u v
  have hh : p.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp.support_nodup,p.length_support,hlen] at hh
  omega

theorem radius_bound (G : SimpleGraph V) (hG : G.Connected) (source : V) :
    radius G source ≤ Fintype.card V-1 := by
  apply Finset.sup_le
  intro v _
  exact dist_le_card_pred G hG source v

theorem radius_pos (G : SimpleGraph V) (hG : G.Connected) (source : V)
    (hn : 2 ≤ Fintype.card V) : 0 < radius G source := by
  letI : Nontrivial V := (Fintype.one_lt_card_iff_nontrivial).mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne source
  exact (hG.pos_dist_of_ne (Ne.symm hv)).trans_le (dist_le_radius G source v)

theorem radius_le_diameter (G : SimpleGraph V) (hG : G.Connected) (source : V) :
    radius G source ≤ G.diam := by
  letI : Nonempty V := ⟨source⟩
  apply Finset.sup_le
  intro v _
  exact G.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)

def data (G : SimpleGraph V) (hG : G.Connected) (source : V) (k : ℕ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card V) : RunParameters.Data where
  n := Fintype.card V
  R := radius G source
  k := k
  degree := G.degree source
  n_large := hn
  radius_pos := radius_pos G hG source hn
  radius_bound := radius_bound G hG source
  packets_pos := hk
  degree_pos := by
    letI : Nontrivial V := (Fintype.one_lt_card_iff_nontrivial).mp (by omega)
    exact hG.preconnected.degree_pos_of_nontrivial source
  degree_bound := by have hh := G.degree_lt_card_verts source; omega

def context (G : SimpleGraph V) (hG : G.Connected) (source : V) (k : ℕ)
    (hk : 0 < k) (hn : 2 ≤ Fintype.card V) : Runtime.Context V where
  data := data G hG source k hk hn
  graph := G
  source := source
  size_eq := rfl
  neighbors := by
    letI : Nontrivial V := (Fintype.one_lt_card_iff_nontrivial).mp (by omega)
    exact NetworkMatrix.connected_neighbors G hG

theorem singleton_all_equal (source : V) (hn : Fintype.card V = 1) : ∀ v : V, v = source := by
  letI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn.le
  exact fun v => Subsingleton.elim v source

/-- The singleton branch already has every packet at every vertex, so its
correct completion time is zero. -/
theorem singleton_broadcast {Packet : Type*} (source : V) (packets : Set Packet)
    (hn : Fintype.card V = 1) :
    Hierarchy.AllKnown Set.univ packets
      (Communication.knowledge {vp : V×Packet | vp.1=source ∧ vp.2∈packets}
        (fun _ => ∅) 0) := by
  intro v _ p hp
  exact ⟨singleton_all_equal source hn v,hp⟩

end
end Congest.GraphData
