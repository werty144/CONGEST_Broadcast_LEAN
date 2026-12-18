import Congest.Hierarchy
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Concrete payload transmissions on simple graph paths

A bounded-congestion path family supplies distinct edge slots. The schedule
sends packet ordinal `p` along hop `h` in superround `p+h`. Its messages are
graph-local, have no edge collisions, and deliver packets in the explicit
synchronous knowledge semantics.
-/

namespace Congest.PacketSchedule

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex Index Packet : Type*} [DecidableEq Vertex] [Fintype Index]
variable {G : SimpleGraph Vertex}

theorem edgeAt_eq {u v : Vertex} (p : G.Walk u v) (h : ℕ) (hh : h < p.length) :
    p.edges[h]'(by simpa using hh) = s(p.getVert h, p.getVert (h + 1)) := by
  induction p generalizing h with
  | nil => simp at hh
  | @cons u v w hadj p ih =>
      cases h with
      | zero => simp [SimpleGraph.Walk.getVert]
      | succ h =>
          simpa only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ,
            SimpleGraph.Walk.getVert] using ih h (by simpa using hh)

theorem edgeAt_mem {u v : Vertex} (p : G.Walk u v) (h : ℕ) (hh : h < p.length) :
    s(p.getVert h, p.getVert (h + 1)) ∈ p.edges := by
  rw [← edgeAt_eq p h hh]
  exact List.getElem_mem _

theorem edgeAt_injective {u v : Vertex} (p : G.Walk u v) (hp : p.IsPath)
    (a b : Fin p.length)
    (heq : s(p.getVert a.val, p.getVert (a.val + 1)) =
      s(p.getVert b.val, p.getVert (b.val + 1))) : a = b := by
  apply Fin.ext
  apply (hp.isTrail.edges_nodup.getElem_inj_iff
    (hi := by simpa using a.isLt) (hj := by simpa using b.isLt)).mp
  simpa only [edgeAt_eq p a.val a.isLt, edgeAt_eq p b.val b.isLt] using heq

structure Family (G : SimpleGraph Vertex) (Index Packet : Type*) where
  start : Index → Vertex
  finish : Index → Vertex
  walk : ∀ i, G.Walk (start i) (finish i)
  simple : ∀ i, (walk i).IsPath
  packets : Index → Set Packet
  ordinal : Index → Packet → ℕ

namespace Family

variable (P : Family G Index Packet)

abbrev Hop := Σ i, Fin (P.walk i).length

def edge (h : P.Hop) : Sym2 Vertex :=
  s((P.walk h.1).getVert h.2.val, (P.walk h.1).getVert (h.2.val + 1))

theorem hop_count_le (e : Sym2 Vertex) :
    Fintype.card {h : P.Hop // P.edge h = e} ≤
      Fintype.card {i : Index // e ∈ (P.walk i).edges} := by
  let f : {h : P.Hop // P.edge h = e} → {i : Index // e ∈ (P.walk i).edges} :=
    fun h => ⟨h.val.1, by
      have hm : P.edge h.val ∈ (P.walk h.val.1).edges := edgeAt_mem _ _ h.val.2.isLt
      simpa only [h.property] using hm⟩
  apply Fintype.card_le_of_injective f
  intro a b hab
  have hi : a.val.1 = b.val.1 := congrArg Subtype.val hab
  apply Subtype.ext
  rcases a with ⟨⟨i, x⟩, ha⟩
  rcases b with ⟨⟨j, y⟩, hb⟩
  dsimp only at hi
  subst j
  have hxy : x = y := edgeAt_injective (P.walk i) (P.simple i) x y (ha.trans hb.symm)
  subst y
  rfl

theorem has_slots (B : ℕ)
    (hcongestion : ∀ e, Fintype.card {i : Index // e ∈ (P.walk i).edges} ≤ B) :
    ∃ slot : P.Hop → ℕ, (∀ h, slot h < B) ∧
      ∀ h h', P.edge h = P.edge h' → slot h = slot h' → h = h' :=
  Pipeline.slots_exist P.edge B (fun e => (P.hop_count_le e).trans (hcongestion e))

def transmissions (B : ℕ) (slot : P.Hop → ℕ) (t : ℕ) : Set (Vertex × Vertex × Packet) :=
  {message | ∃ i : Index, ∃ h : Fin (P.walk i).length, ∃ packet : Packet,
    packet ∈ P.packets i ∧
    message = ((P.walk i).getVert h.val, (P.walk i).getVert (h.val + 1), packet) ∧
    t = Pipeline.sendRound B (slot ⟨i, h⟩) (P.ordinal i packet) h.val}

theorem transmissions_adj (B : ℕ) (slot : P.Hop → ℕ) (t : ℕ)
    (u v : Vertex) (packet : Packet) (h : (u, v, packet) ∈ P.transmissions B slot t) :
    G.Adj u v := by
  obtain ⟨i, hop, _p, _hp, heq, _ht⟩ := h
  have huv : u = (P.walk i).getVert hop.val ∧ v = (P.walk i).getVert (hop.val + 1) :=
    ⟨congrArg Prod.fst heq, congrArg (fun m => m.2.1) heq⟩
  rw [huv.1, huv.2]
  exact (P.walk i).adj_getVert_succ hop.isLt

theorem no_edge_collision (B : ℕ) (hB : 0 < B) (slot : P.Hop → ℕ)
    (hslot : ∀ h, slot h < B)
    (hunique : ∀ h h', P.edge h = P.edge h' → slot h = slot h' → h = h')
    (hordinal : ∀ i, Set.InjOn (P.ordinal i) (P.packets i))
    (t : ℕ) (m m' : Vertex × Vertex × Packet)
    (hm : m ∈ P.transmissions B slot t) (hm' : m' ∈ P.transmissions B slot t)
    (hedge : s(m.1, m.2.1) = s(m'.1, m'.2.1)) : m = m' := by
  obtain ⟨i, hop, packet, hpacket, rfl, ht⟩ := hm
  obtain ⟨j, hop', packet', hpacket', rfl, ht'⟩ := hm'
  have hcollision := Pipeline.no_edge_collision P.edge slot (fun h => h.2.val) hB hslot hunique
    (h := ⟨i, hop⟩) (h' := ⟨j, hop'⟩) hedge (ht.symm.trans ht')
  have hh := hcollision.1
  have hi : i = j := congrArg Sigma.fst hh
  subst j
  have hhop : hop = hop' := Sigma.mk.inj_iff.mp hh |>.2 |> eq_of_heq
  subst hop'
  have hp : packet = packet' := hordinal i hpacket hpacket' hcollision.2
  subst packet'
  rfl

theorem packet_delivered (B L Q : ℕ) (slot : P.Hop → ℕ)
    (hslot : ∀ h, slot h < B) (hlength : ∀ i, (P.walk i).length ≤ L)
    (hordinal : ∀ i, ∀ packet ∈ P.packets i, P.ordinal i packet < Q)
    (initial : Set (Vertex × Packet)) (i : Index) (packet : Packet)
    (hpacket : packet ∈ P.packets i) (hknown : (P.start i, packet) ∈ initial) :
    (P.finish i, packet) ∈ Communication.knowledge initial (P.transmissions B slot) (B * (L + Q)) := by
  let p := P.walk i
  let slots : ℕ → ℕ := fun h => if hh : h < p.length then slot ⟨i, ⟨h, hh⟩⟩ else 0
  have hs (h : ℕ) (hh : h < p.length) : slots h = slot ⟨i, ⟨h, hh⟩⟩ := by
    simp only [slots, dif_pos hh]
  have h := Communication.pipeline_delivers_packet initial (P.transmissions B slot)
    p.getVert packet B (P.ordinal i packet) p.length L Q slots
    (fun h hh => by rw [hs h hh]; exact hslot _) (by simpa [p] using hknown)
    (fun h hh => by
      refine ⟨i, ⟨h, hh⟩, packet, hpacket, rfl, ?_⟩
      rw [hs h hh])
    (hlength i) (hordinal i packet hpacket)
  simpa only [SimpleGraph.Walk.getVert_length] using h

end Family
end
end Congest.PacketSchedule
