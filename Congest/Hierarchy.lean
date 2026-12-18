import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Fixed-slot pipelines and reverse delivery through a hierarchy

The first section proves that the usual per-path pipeline has causal send
times, no edge collisions when slots are distinct, and the advertised
deadline. The second section proves that complete packet transfers along
the retained routes, in reverse phase order, deliver every packet.

The route families and their coverage are inputs. This file does not prove
that `InstallPaths` computes these families, or turn the paper's pseudocode
into a formal CONGEST state machine. Those are separate obligations.
-/

namespace Congest

open scoped BigOperators

namespace Pipeline

/-- An edge congestion bound supplies one slot per hop occurrence, with
distinct slots for distinct occurrences on the same edge. The finite
enumeration here is a mathematical existence construction; sorting the
shared path identifiers is an operational realization. -/
theorem slots_exist {Hop Edge : Type*} [Fintype Hop] [DecidableEq Edge]
    (edge : Hop → Edge) (B : ℕ)
    (hcongestion : ∀ e, Fintype.card {h // edge h = e} ≤ B) :
    ∃ slot : Hop → ℕ, (∀ h, slot h < B) ∧
      ∀ h h', edge h = edge h' → slot h = slot h' → h = h' := by
  classical
  let encode : ∀ e, {h // edge h = e} ↪ Fin B := fun e =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hcongestion e))
  let slot : Hop → Fin B := fun h => encode (edge h) ⟨h, rfl⟩
  have at_edge (e : Edge) (h : Hop) (he : edge h = e) :
      slot h = encode e ⟨h, he⟩ := by
    subst e
    rfl
  refine ⟨fun h => (slot h).val, fun h => (slot h).isLt, ?_⟩
  intro h h' he hs
  have hs' : slot h = slot h' := Fin.ext hs
  have hh : encode (edge h') ⟨h, he⟩ = encode (edge h') ⟨h', rfl⟩ := by
    rw [← at_edge (edge h') h he, ← at_edge (edge h') h' rfl]
    exact hs'
  exact congrArg Subtype.val ((encode (edge h')).injective hh)

/-- Round zero is the first communication round. A packet numbered `p`
traverses its hop numbered `h` in superround `p + h`. -/
def sendRound (B slot p h : ℕ) : ℕ := B * (p + h) + slot

/-- A packet has arrived before its next hop is scheduled, even when the
two edges assign different slots to this path. -/
theorem causal {B slot nextSlot p h : ℕ} (hslot : slot < B) :
    sendRound B slot p h + 1 ≤ sendRound B nextSlot p (h + 1) := by
  unfold sendRound
  have hs : slot + 1 ≤ B := hslot
  calc
    B * (p + h) + slot + 1 ≤ B * (p + h) + B := by omega
    _ = B * (p + (h + 1)) := by ring
    _ ≤ B * (p + (h + 1)) + nextSlot := by omega

/-- Every packet of a route of at most `L` hops and at most `Q` packets
arrives by the end of `L + Q` superrounds. -/
theorem arrives_by_deadline {B slot p h L Q : ℕ}
    (hslot : slot < B) (hp : p < Q) (hh : h < L) :
    sendRound B slot p h + 1 ≤ B * (L + Q) := by
  unfold sendRound
  calc
    B * (p + h) + slot + 1 ≤ B * (p + h) + B := by omega
    _ = B * (p + h + 1) := by ring
    _ ≤ B * (L + Q) := Nat.mul_le_mul_left B (by omega)

/-- A hop is a path occurrence on an edge. Distinct occurrences on the same
edge must have distinct slots. Under that rule, two scheduled transmissions
using that edge in the same round are the same hop and the same packet. -/
theorem no_edge_collision {Hop Edge : Type*}
    (edge : Hop → Edge) (slot position : Hop → ℕ) {B : ℕ}
    (hB : 0 < B) (hslot : ∀ h, slot h < B)
    (hunique : ∀ h h', edge h = edge h' → slot h = slot h' → h = h')
    {h h' : Hop} {p p' : ℕ} (hedge : edge h = edge h')
    (htime : sendRound B (slot h) p (position h) =
      sendRound B (slot h') p' (position h')) : h = h' ∧ p = p' := by
  have hs : slot h = slot h' := by
    have hm := congrArg (fun t => t % B) htime
    simpa [sendRound, Nat.add_mod, Nat.mod_eq_of_lt (hslot h),
      Nat.mod_eq_of_lt (hslot h')] using hm
  have heq := hunique h h' hedge hs
  subst h'
  have hm : B * (p + position h) = B * (p' + position h) := by
    exact Nat.add_right_cancel htime
  have hp := Nat.mul_left_cancel hB hm
  exact ⟨rfl, Nat.add_right_cancel hp⟩

/-- The concrete parameters in Algorithm 6 give at most `48 * B * guess`
communication rounds per delivery phase. -/
theorem phase_deadline {B H guess : ℕ} (hH : H ≤ 4 * guess) :
    B * (8 * H + 16 * guess) ≤ 48 * B * guess := by
  calc
    B * (8 * H + 16 * guess) ≤ B * (8 * (4 * guess) + 16 * guess) :=
      Nat.mul_le_mul_left B (by omega)
    _ = 48 * B * guess := by ring

end Pipeline

namespace Communication

variable {Vertex Packet : Type*}

/-- Packets known after each round of a specified network execution.
A reception adds a packet only if the sender knew it before that round. -/
def knowledge (initial : Set (Vertex × Packet))
    (transmissions : ℕ → Set (Vertex × Vertex × Packet)) : ℕ → Set (Vertex × Packet)
  | 0 => initial
  | t + 1 => knowledge initial transmissions t ∪
      {vp | ∃ u, (u, vp.1, vp.2) ∈ transmissions t ∧
        (u, vp.2) ∈ knowledge initial transmissions t}

theorem knowledge_mono (initial : Set (Vertex × Packet))
    (transmissions : ℕ → Set (Vertex × Vertex × Packet)) :
    Monotone (knowledge initial transmissions) := by
  apply monotone_nat_of_le_succ
  intro t
  exact Set.subset_union_left

theorem receive {initial : Set (Vertex × Packet)}
    {transmissions : ℕ → Set (Vertex × Vertex × Packet)}
    {u v : Vertex} {p : Packet} {t : ℕ}
    (hsend : (u, v, p) ∈ transmissions t)
    (hknown : (u, p) ∈ knowledge initial transmissions t) :
    (v, p) ∈ knowledge initial transmissions (t + 1) :=
  Or.inr ⟨u, hsend, hknown⟩

/-- Arrival time of a packet at a route position under the fixed-slot
pipeline. Position zero is the initially informed endpoint. -/
def arrivalTime (B : ℕ) (slot : ℕ → ℕ) (packet : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => Pipeline.sendRound B (slot h) packet h + 1

/-- Induction over actual send/receive events: the packet is known at each
successive path vertex by its scheduled arrival time. -/
theorem packet_at_position
    (initial : Set (Vertex × Packet))
    (transmissions : ℕ → Set (Vertex × Vertex × Packet))
    (node : ℕ → Vertex) (payload : Packet) (B packet length : ℕ) (slot : ℕ → ℕ)
    (hslot : ∀ h < length, slot h < B)
    (hsource : (node 0, payload) ∈ initial)
    (htransmit : ∀ h < length, (node h, node (h + 1), payload) ∈
      transmissions (Pipeline.sendRound B (slot h) packet h))
    (position : ℕ) (hposition : position ≤ length) :
    (node position, payload) ∈
      knowledge initial transmissions (arrivalTime B slot packet position) := by
  induction position with
  | zero => exact hsource
  | succ position ih =>
      have hp : position < length := by omega
      have hk := ih (Nat.le_of_lt hp)
      have htime : arrivalTime B slot packet position ≤
          Pipeline.sendRound B (slot position) packet position := by
        cases position with
        | zero => exact Nat.zero_le _
        | succ h =>
            exact Pipeline.causal (hslot h (by omega))
      exact receive (htransmit position hp)
        ((knowledge_mono initial transmissions htime) hk)

/-- This is packet delivery in the explicit network knowledge semantics,
not just an inequality between scheduled times. Edge feasibility and the
one-message capacity are supplied by adjacency and `no_edge_collision` for
the chosen route family. -/
theorem pipeline_delivers_packet
    (initial : Set (Vertex × Packet))
    (transmissions : ℕ → Set (Vertex × Vertex × Packet))
    (node : ℕ → Vertex) (payload : Packet) (B packet length L Q : ℕ) (slot : ℕ → ℕ)
    (hslot : ∀ h < length, slot h < B)
    (hsource : (node 0, payload) ∈ initial)
    (htransmit : ∀ h < length, (node h, node (h + 1), payload) ∈
      transmissions (Pipeline.sendRound B (slot h) packet h))
    (hlength : length ≤ L) (hpacket : packet < Q) :
    (node length, payload) ∈ knowledge initial transmissions (B * (L + Q)) := by
  have hk := packet_at_position initial transmissions node payload B packet length slot
    hslot hsource htransmit length le_rfl
  have ht : arrivalTime B slot packet length ≤ B * (L + Q) := by
    cases length with
    | zero => exact Nat.zero_le _
    | succ h =>
        exact Pipeline.arrives_by_deadline (hslot h (Nat.lt_succ_self h)) hpacket (by omega)
  exact (knowledge_mono initial transmissions ht) hk

end Communication

namespace Hierarchy

variable {Vertex Packet : Type*}

/-- A retained path together with the subset of packets assigned to it.
`endpoint` is blue; delivery runs from it back to `origin`. -/
structure Route (Vertex Packet : Type*) where
  origin : Vertex
  endpoint : Vertex
  packets : Set Packet

/-- `known` records the vertex/packet pairs already delivered. -/
def AllKnown (vertices : Set Vertex) (packets : Set Packet)
    (known : Set (Vertex × Packet)) : Prop :=
  ∀ v ∈ vertices, ∀ p ∈ packets, (v, p) ∈ known

/-- The effect of completing all transfers in one delivery phase. This
operator is an endpoint-level specification of a successfully run pipeline. -/
def deliverPhase (routes : Set (Route Vertex Packet))
    (known : Set (Vertex × Packet)) : Set (Vertex × Packet) :=
  known ∪ {vp | ∃ route ∈ routes,
    route.origin = vp.1 ∧ vp.2 ∈ route.packets ∧ (route.endpoint, vp.2) ∈ known}

theorem known_subset_deliverPhase (routes : Set (Route Vertex Packet))
    (known : Set (Vertex × Packet)) : known ⊆ deliverPhase routes known :=
  Set.subset_union_left

/-- Coverage of each removed vertex's packets suffices for one reverse
delivery step. Neither distinct endpoints nor independence is needed here. -/
theorem deliverPhase_correct
    (current next removed : Set Vertex) (packets : Set Packet)
    (routes : Set (Route Vertex Packet)) (known : Set (Vertex × Packet))
    (hpartition : current ⊆ next ∪ removed)
    (hcover : ∀ v ∈ removed, ∀ p ∈ packets, ∃ route ∈ routes,
      route.origin = v ∧ route.endpoint ∈ next ∧ p ∈ route.packets)
    (hknown : AllKnown next packets known) :
    AllKnown current packets (deliverPhase routes known) := by
  intro v hv p hp
  rcases hpartition hv with hn | hd
  · exact Or.inl (hknown v hn p hp)
  · rcases hcover v hd p hp with ⟨route, hr, ho, he, hpack⟩
    exact Or.inr ⟨route, hr, ho, hpack, hknown route.endpoint he p hp⟩

/-- Apply phases `count - 1, ..., 0`, in that order. -/
def deliverDescending (routes : ℕ → Set (Route Vertex Packet)) :
    ℕ → Set (Vertex × Packet) → Set (Vertex × Packet)
  | 0, known => known
  | count + 1, known => deliverDescending routes count (deliverPhase (routes count) known)

/-- The complete backwards induction used in Lemma A.5. The only phase
hypothesis is the precise packet-transfer specification proved above. -/
theorem deliverDescending_correct
    (W : ℕ → Set Vertex) (packets : Set Packet)
    (routes : ℕ → Set (Route Vertex Packet)) (count : ℕ)
    (hphase : ∀ i < count, ∀ known, AllKnown (W (i + 1)) packets known →
      AllKnown (W i) packets (deliverPhase (routes i) known))
    (known : Set (Vertex × Packet)) (hknown : AllKnown (W count) packets known) :
    AllKnown (W 0) packets (deliverDescending routes count known) := by
  induction count generalizing known with
  | zero => exact hknown
  | succ count ih =>
      apply ih
      · intro i hi
        exact hphase i (Nat.lt_trans hi (Nat.lt_succ_self count))
      · exact hphase count (Nat.lt_succ_self count) known hknown

/-- If the remaining set is the singleton source and every removed vertex
has complete route coverage, reversing the phases broadcasts all packets. -/
theorem broadcast_from_terminal_singleton
    (source : Vertex) (W removed : ℕ → Set Vertex) (packets : Set Packet)
    (routes : ℕ → Set (Route Vertex Packet)) (count : ℕ)
    (hstart : W 0 = Set.univ) (hterminal : W count = {source})
    (hpartition : ∀ i < count, W i ⊆ W (i + 1) ∪ removed i)
    (hcover : ∀ i < count, ∀ v ∈ removed i, ∀ p ∈ packets, ∃ route ∈ routes i,
      route.origin = v ∧ route.endpoint ∈ W (i + 1) ∧ p ∈ route.packets) :
    AllKnown Set.univ packets
      (deliverDescending routes count {vp | vp.1 = source ∧ vp.2 ∈ packets}) := by
  have hi : AllKnown (W count) packets {vp | vp.1 = source ∧ vp.2 ∈ packets} := by
    intro v hv p hp
    have hv' : v = source := by simpa [hterminal] using hv
    exact ⟨hv', hp⟩
  have h := deliverDescending_correct W packets routes count
    (fun i hi known hk => deliverPhase_correct (W i) (W (i + 1)) (removed i)
      packets (routes i) known (hpartition i hi) (hcover i hi) hk)
    {vp | vp.1 = source ∧ vp.2 ∈ packets} hi
  simpa [hstart] using h

/-- Summing the cost of the reverse delivery phases. -/
theorem total_phase_cost (cost : ℕ → ℕ) (count budget : ℕ)
    (hcost : ∀ i < count, cost i ≤ budget) :
    (∑ i ∈ Finset.range count, cost i) ≤ count * budget := by
  calc
    (∑ i ∈ Finset.range count, cost i) ≤ ∑ _i ∈ Finset.range count, budget := by
      apply Finset.sum_le_sum
      intro i hi
      exact hcost i (Finset.mem_range.mp hi)
    _ = count * budget := by simp

end Hierarchy

end Congest
