import Congest.ConcreteBFS
import Congest.ConcreteBFSTree

/-! Physical-port identities and the canonical BFS parent tree. -/

namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
open scoped BigOperators
noncomputable section

universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]

theorem neighbor_adj (v : Id) (p : Fin (rawView G v).ports) : G.Adj v (neighbor G v p) :=
  port_adj G v (portEquiv G v p)

theorem neighbor_injective (v : Id) : Function.Injective (neighbor G v) := by
  intro p q hpq
  exact (portEquiv G v).injective (Subtype.ext hpq)

theorem neighbor_exists {v w : Id} (hvw : G.Adj v w) :
    ∃ p : Fin (rawView G v).ports, neighbor G v p = w := by
  let q : Port (view G v) := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvw⟩⟩
  exact ⟨(portEquiv G v).symm q,by simp [neighbor,q]⟩

theorem neighbor_backPort (v : Id) (p : Fin (rawView G v).ports) :
    neighbor G (neighbor G v p) (backPort G v p) = v := by
  simp [neighbor,backPort,reversePort]

theorem neighbor_image (v : Id) :
    Finset.univ.image (neighbor G v) = (view G v).neighbors := by
  ext w
  constructor
  · intro hw
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hw
    exact (portEquiv G v p).property
  · intro hw
    let q : Port (view G v) := ⟨w,hw⟩
    exact Finset.mem_image.mpr ⟨(portEquiv G v).symm q,Finset.mem_univ _,by simp [neighbor,q]⟩

theorem sum_ports (v : Id) (f : Id → ℕ) :
    ∑ p : Fin (rawView G v).ports, f (neighbor G v p) = ∑ w ∈ (view G v).neighbors, f w := by
  rw [← neighbor_image G v,Finset.sum_image]
  exact fun p _ q _ h => neighbor_injective G v h

theorem dist_neighbor_le (hG : G.Connected) (source v : Id) (p : Fin (rawView G v).ports) :
    G.dist source (neighbor G v p) ≤ G.dist source v+1 ∧
    G.dist source v ≤ G.dist source (neighbor G v p)+1 := by
  have ha := neighbor_adj G v p
  have ha1 : G.dist v (neighbor G v p) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha
  have ha2 : G.dist (neighbor G v p) v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha.symm
  constructor
  · simpa only [ha1] using (hG.dist_triangle (u:=source) (v:=v) (w:=neighbor G v p))
  · simpa only [ha2] using (hG.dist_triangle (u:=source) (v:=neighbor G v p) (w:=v))

theorem predecessor_exists (hG : G.Connected) (source v : Id) (hv : v ≠ source) :
    ∃ p : Fin (rawView G v).ports,
      G.dist source (neighbor G v p)+1 = G.dist source v := by
  obtain ⟨walk,hwalk⟩ := hG.exists_walk_length_eq_dist v source
  cases walk with
  | nil => exact False.elim (hv rfl)
  | cons ha tail =>
      obtain ⟨p,hp⟩ := neighbor_exists G ha
      refine ⟨p,?_⟩
      have hshort := G.dist_le tail
      rw [SimpleGraph.dist_comm] at hshort
      have hdist := (dist_neighbor_le G hG source v p).2
      rw [hp] at hdist ⊢
      simp only [SimpleGraph.Walk.length_cons,SimpleGraph.dist_comm (G:=G) (u:=v) (v:=source)] at hwalk
      omega

def parentPort (source v : Id) : Option (Fin (rawView G v).ports) :=
  firstPort (fun p => decide (G.dist source (neighbor G v p)+1 = G.dist source v))

theorem parentPort_source (source : Id) : parentPort G source source = none := by
  apply (firstPort_none _).mpr
  intro p
  simp [SimpleGraph.dist_self]

theorem parentPort_some_depth (source v : Id) {p : Fin (rawView G v).ports}
    (hp : parentPort G source v = some p) :
    G.dist source (neighbor G v p)+1 = G.dist source v := by
  have hh := firstPort_some _ hp
  exact of_decide_eq_true hh

theorem parentPort_ne_none (hG : G.Connected) (source v : Id) (hv : v ≠ source) :
    parentPort G source v ≠ none := by
  intro hnone
  obtain ⟨p,hp⟩ := predecessor_exists G hG source v hv
  have hh := (firstPort_none _).mp hnone p
  simp [hp] at hh

def parentVertex (source v : Id) : Id :=
  match parentPort G source v with
  | none => source
  | some p => neighbor G v p

theorem parentVertex_source (source : Id) : parentVertex G source source = source := by
  simp [parentVertex,parentPort_source]

theorem parentVertex_depth (hG : G.Connected) (source v : Id) (hv : v ≠ source) :
    G.dist source (parentVertex G source v)+1 = G.dist source v := by
  cases hp : parentPort G source v with
  | none => exact False.elim (parentPort_ne_none G hG source v hv hp)
  | some p => simpa [parentVertex,hp] using parentPort_some_depth G source v hp

def tree (hG : G.Connected) (source : Id) : RootedTree Id where
  root := source
  depth := G.dist source
  parent := parentVertex G source
  radius := GraphData.radius G source
  depth_root := G.dist_self
  depth_zero v hv := ((hG.dist_eq_zero_iff).mp hv).symm
  parent_root := parentVertex_source G source
  parent_depth v hv := parentVertex_depth G hG source v hv
  depth_bound := GraphData.dist_le_radius G source

theorem parentPort_back_iff (hG : G.Connected) (source v : Id)
    (p : Fin (rawView G v).ports) :
    parentPort G source (neighbor G v p) = some (backPort G v p) ↔
      neighbor G v p ∈ (tree G hG source).children v := by
  rw [RootedTree.mem_children]
  change _ ↔ neighbor G v p ≠ source ∧ parentVertex G source (neighbor G v p) = v
  constructor
  · intro hp
    constructor
    · intro hn
      have hh := parentPort_some_depth G source (neighbor G v p) hp
      have hd : G.dist source (neighbor G v p) = 0 := by simp [hn,SimpleGraph.dist_self]
      omega
    · simp [parentVertex,hp,neighbor_backPort]
  · rintro ⟨hne,hparent⟩
    cases hq : parentPort G source (neighbor G v p) with
    | none => exact False.elim (parentPort_ne_none G hG source _ hne hq)
    | some q =>
        have hnq : neighbor G (neighbor G v p) q = v := by
          simpa [parentVertex,hq] using hparent
        have hqp : q = backPort G v p := neighbor_injective G _ (hnq.trans (neighbor_backPort G v p).symm)
        simpa only [hqp]

theorem child_adj (hG : G.Connected) (source : Id) {v w : Id}
    (hw : w ∈ (tree G hG source).children v) : G.Adj v w := by
  obtain ⟨hne,hparent⟩ := (RootedTree.mem_children _ v w).mp hw
  change w ≠ source at hne
  change parentVertex G source w = v at hparent
  cases hp : parentPort G source w with
  | none => exact False.elim (parentPort_ne_none G hG source w hne hp)
  | some p =>
      have hh : neighbor G w p = v := by simpa [parentVertex,hp] using hparent
      simpa only [hh] using (neighbor_adj G w p).symm

theorem sum_child_ports (hG : G.Connected) (source v : Id) (f : Id → ℕ) :
    (∑ p : Fin (rawView G v).ports,
      if parentPort G source (neighbor G v p) = some (backPort G v p) then f (neighbor G v p) else 0) =
      ∑ w ∈ (tree G hG source).children v, f w := by
  simp only [parentPort_back_iff G hG source v]
  change (∑ p : Fin (rawView G v).ports,
      (fun w => if w ∈ (tree G hG source).children v then f w else 0) (neighbor G v p)) = _
  rw [sum_ports G v (fun w => if w ∈ (tree G hG source).children v then f w else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext w
  simp only [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hw
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,child_adj G hG source hw⟩,hw⟩

theorem sup_child_ports (hG : G.Connected) (source v : Id) (f : Id → ℕ) :
    Finset.univ.sup (fun p : Fin (rawView G v).ports =>
      if parentPort G source (neighbor G v p) = some (backPort G v p) then f (neighbor G v p) else 0) =
      ((tree G hG source).children v).sup f := by
  apply le_antisymm
  · apply Finset.sup_le
    intro p _
    split_ifs with hp
    · exact Finset.le_sup (f:=f) ((parentPort_back_iff G hG source v p).mp hp)
    · exact Nat.zero_le _
  · apply Finset.sup_le
    intro w hw
    obtain ⟨p,hp⟩ := neighbor_exists G (child_adj G hG source hw)
    have hc : parentPort G source (neighbor G v p) = some (backPort G v p) :=
      (parentPort_back_iff G hG source v p).mpr (hp.symm ▸ hw)
    have hh := Finset.le_sup (s:=Finset.univ)
      (f:=fun q : Fin (rawView G v).ports =>
        if parentPort G source (neighbor G v q) = some (backPort G v q) then f (neighbor G v q) else 0)
      (Finset.mem_univ p)
    simpa only [hc,if_true,hp] using hh

end
end Congest.ConcreteBFS
