import Congest.PacketSchedule

/-!
# Edge slots computed from local token identifiers

An endpoint ranks a token by counting the smaller identifiers in its local
edge-user set. The two endpoints of an installed edge have the same ID set,
so this graph-independent recipe gives their common serialization slots.
-/

namespace Congest.LocalSlots

/-- Supplied network identifiers. They are input metadata, not an
enumeration inferred from the network topology or remaining set. -/
class Labeling (Vertex : Type*) where
  id : Vertex ↪ ℕ

variable {Id : Type*} [LinearOrder Id]

def rank (users : Finset Id) (token : Id) : ℕ := (users.filter (· < token)).card

theorem rank_lt_card (users : Finset Id) (token : Id) (htoken : token ∈ users) :
    rank users token < users.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hx : token ∈ users.filter (· < token) := by rw [heq]; exact htoken
  exact lt_irrefl token (Finset.mem_filter.mp hx).2

theorem rank_strictMono (users : Finset Id) {a b : Id}
    (ha : a ∈ users) (hab : a < b) : rank users a < rank users b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxu, hxa⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxu, hxa.trans hab⟩
  · intro heq
    have hx : a ∈ users.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at hx
    exact lt_irrefl a (Finset.mem_filter.mp hx).2

theorem rank_injective (users : Finset Id) : Set.InjOn (rank users) (↑users : Set Id) := by
  intro a ha b hb heq
  rcases lt_trichotomy a b with hab | hab | hab
  · have h := rank_strictMono users ha hab
    omega
  · exact hab
  · have h := rank_strictMono users hb hab
    omega

theorem shared_rank (left right : Finset Id) (hshared : left = right) (token : Id) :
    rank left token = rank right token := by rw [hshared]

section Paths

variable {Vertex Index Packet : Type*} [DecidableEq Vertex] [Fintype Index] [LinearOrder Index]
variable {G : SimpleGraph Vertex} (P : PacketSchedule.Family G Index Packet)

def edgeUsers (e : Sym2 Vertex) : Finset Index := Finset.univ.filter (fun i => e ∈ (P.walk i).edges)

def slot (hop : P.Hop) : ℕ := rank (edgeUsers P (P.edge hop)) hop.1

theorem hop_mem_users (hop : P.Hop) : hop.1 ∈ edgeUsers P (P.edge hop) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, PacketSchedule.edgeAt_mem _ _ hop.2.isLt⟩

theorem slot_lt (B : ℕ)
    (hbound : ∀ e, Fintype.card {i : Index // e ∈ (P.walk i).edges} ≤ B) (hop : P.Hop) :
    slot P hop < B := by
  have hcard : (edgeUsers P (P.edge hop)).card ≤ B := by
    simpa only [Fintype.card_subtype, edgeUsers] using hbound (P.edge hop)
  exact (rank_lt_card _ _ (hop_mem_users P hop)).trans_le hcard

theorem slot_unique (h h' : P.Hop) (he : P.edge h = P.edge h')
    (hs : slot P h = slot P h') : h = h' := by
  have hh : h.1 ∈ edgeUsers P (P.edge h') := by rw [← he]; exact hop_mem_users P h
  have hhs : rank (edgeUsers P (P.edge h')) h.1 = rank (edgeUsers P (P.edge h')) h'.1 := by
    simpa only [slot, he] using hs
  have hi : h.1 = h'.1 := rank_injective _ hh (hop_mem_users P h') hhs
  rcases h with ⟨i, p⟩
  rcases h' with ⟨j, q⟩
  dsimp only at hi
  subst j
  have hpq := PacketSchedule.edgeAt_injective (P.walk i) (P.simple i) p q he
  subst q
  rfl

end Paths
end Congest.LocalSlots
