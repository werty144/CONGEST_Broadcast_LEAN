import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Integral pseudoflows obtained from concrete graph paths

Paths are indexed by a finite type, so identical paths retain their separate
multiplicities. Each path sends one unit along its directed arcs. The balance,
capacity, volume and objective bounds are proved from the graph walks.
-/

namespace Congest.PathComparator

open scoped BigOperators

variable {Vertex : Type*} [DecidableEq Vertex]
variable {G : SimpleGraph Vertex}

/-- The number of traversals of a directed arc by a graph walk. -/
def arcCount {u v : Vertex} (p : G.Walk u v) (a b : Vertex) : ℕ :=
  (p.darts.map SimpleGraph.Dart.toProd).count (a, b)

@[simp] theorem arcCount_nil (u a b : Vertex) : arcCount (.nil : G.Walk u u) a b = 0 := rfl

@[simp] theorem arcCount_cons {u v w : Vertex} (h : G.Adj u v) (p : G.Walk v w)
    (a b : Vertex) : arcCount (.cons h p) a b =
      arcCount p a b + if u = a ∧ v = b then 1 else 0 := by
  simp only [arcCount, SimpleGraph.Walk.darts_cons, List.map_cons, List.count_cons,
    beq_iff_eq, Prod.mk.injEq]

theorem arcCount_zero_of_not_adj {u v : Vertex} (p : G.Walk u v) (a b : Vertex)
    (hnot : ¬G.Adj a b) : arcCount p a b = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨d, _hd, heq⟩ := List.mem_map.mp hm
  have ha := d.adj
  change G.Adj d.toProd.1 d.toProd.2 at ha
  rw [heq] at ha
  exact hnot ha

/-- No arc of a comparator path leaves a blue vertex. -/
def NoBlueTail (blue : Set Vertex) {u v : Vertex} (p : G.Walk u v) : Prop :=
  ∀ d ∈ p.darts, d.fst ∉ blue

theorem arcCount_zero_from_blue {u v : Vertex} (p : G.Walk u v) (blue : Set Vertex)
    (hblue : NoBlueTail blue p) (a b : Vertex) (ha : a ∈ blue) : arcCount p a b = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro hm
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
  have hfst : d.fst = a := congrArg Prod.fst heq
  exact hblue d hd (hfst ▸ ha)

omit [DecidableEq Vertex] in
/-- Stop an oriented walk at its first blue vertex. Its edge and vertex
lists are subsequences of the original lists, so neither length nor any
edge congestion can increase. -/
theorem first_blue_prefix (blue : Set Vertex) {u v : Vertex} (p : G.Walk u v)
    (hfinish : v ∈ blue) :
    ∃ b ∈ blue, ∃ q : G.Walk u b, q.length ≤ p.length ∧
      q.support.Sublist p.support ∧ q.edges.Sublist p.edges ∧ NoBlueTail blue q := by
  classical
  induction p with
  | nil =>
      refine ⟨_, hfinish, .nil, le_rfl, List.Sublist.refl _, List.Sublist.refl _, ?_⟩
      simp [NoBlueTail]
  | @cons u v w hadj p ih =>
      by_cases hu : u ∈ blue
      · refine ⟨u, hu, .nil, Nat.zero_le _, ?_, List.nil_sublist _, ?_⟩
        · exact List.Sublist.cons₂ u (List.nil_sublist _)
        · simp [NoBlueTail]
      · obtain ⟨b, hb, q, hlength, hsupport, hedges, hblue⟩ := ih hfinish
        refine ⟨b, hb, .cons hadj q, Nat.succ_le_succ hlength,
          List.Sublist.cons₂ u hsupport, List.Sublist.cons₂ s(u, v) hedges, ?_⟩
        intro d hd
        simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hu
        · exact hblue d hd

omit [DecidableEq Vertex] in
/-- Trimming preserves simplicity as well as the other comparator
properties. -/
theorem first_blue_path (blue : Set Vertex) {u v : Vertex} (p : G.Walk u v)
    (hp : p.IsPath) (hfinish : v ∈ blue) :
    ∃ b ∈ blue, ∃ q : G.Walk u b, q.IsPath ∧ q.length ≤ p.length ∧
      q.edges.Sublist p.edges ∧ NoBlueTail blue q := by
  obtain ⟨b, hb, q, hlength, hsupport, hedges, hblue⟩ := first_blue_prefix blue p hfinish
  exact ⟨b, hb, q, SimpleGraph.Walk.IsPath.mk' (hsupport.nodup hp.support_nodup),
    hlength, hedges, hblue⟩

variable [Fintype Vertex]

def departures {u v : Vertex} (p : G.Walk u v) (a : Vertex) : ℕ :=
  ∑ b, arcCount p a b

def arrivals {u v : Vertex} (p : G.Walk u v) (a : Vertex) : ℕ :=
  ∑ b, arcCount p b a

@[simp] theorem departures_nil (u a : Vertex) : departures (.nil : G.Walk u u) a = 0 := by
  simp [departures]

@[simp] theorem arrivals_nil (u a : Vertex) : arrivals (.nil : G.Walk u u) a = 0 := by
  simp [arrivals]

@[simp] theorem departures_cons {u v w : Vertex} (h : G.Adj u v) (p : G.Walk v w)
    (a : Vertex) : departures (.cons h p) a = departures p a + if u = a then 1 else 0 := by
  simp [departures, Finset.sum_add_distrib, ite_and]

@[simp] theorem arrivals_cons {u v w : Vertex} (h : G.Adj u v) (p : G.Walk v w)
    (a : Vertex) : arrivals (.cons h p) a = arrivals p a + if v = a then 1 else 0 := by
  simp [arrivals, Finset.sum_add_distrib, ite_and]

/-- Every internal visit contributes one arrival and one departure. -/
theorem walk_balance {u v : Vertex} (p : G.Walk u v) (a : Vertex) :
    departures p a + (if v = a then 1 else 0) =
      arrivals p a + (if u = a then 1 else 0) := by
  induction p with
  | nil => simp
  | cons h p ih =>
      simp only [departures_cons, arrivals_cons]
      omega

theorem total_departures {u v : Vertex} (p : G.Walk u v) :
    (∑ a, departures p a) = p.length := by
  induction p with
  | nil => simp
  | cons h p ih => simp [Finset.sum_add_distrib, ih]

omit [Fintype Vertex] in
theorem arcCount_le_edgeCount {u v : Vertex} (p : G.Walk u v) (a b : Vertex) :
    arcCount p a b ≤ p.edges.count s(a, b) := by
  have hh := List.count_le_count_map
    (l := p.darts.map SimpleGraph.Dart.toProd)
    (f := fun ab : Vertex × Vertex => Sym2.mk ab) (x := (a, b))
  simpa [arcCount, SimpleGraph.Walk.edges, List.map_map, Function.comp_def,
    SimpleGraph.Dart.edge] using hh

omit [Fintype Vertex] in
theorem arcCount_le_edgeIndicator {u v : Vertex} (p : G.Walk u v) (hp : p.IsPath)
    (a b : Vertex) : arcCount p a b ≤ if s(a, b) ∈ p.edges then 1 else 0 := by
  have hh := arcCount_le_edgeCount p a b
  simpa only [List.count_eq_of_nodup hp.isTrail.edges_nodup] using hh

/-- A finite indexed multiset of paths. No quotient identifies equal copies. -/
structure Family (G : SimpleGraph Vertex) (Index : Type*) where
  start : Index → Vertex
  finish : Index → Vertex
  walk : ∀ i, G.Walk (start i) (finish i)

namespace Family

variable {Index : Type*} [Fintype Index] (P : Family G Index)

def flow (a b : Vertex) : ℕ := ∑ i, arcCount (P.walk i) a b
def injection (v : Vertex) : ℕ := ∑ i, if P.start i = v then 1 else 0
def absorption (v : Vertex) : ℕ := ∑ i, if P.finish i = v then 1 else 0
def outflow (v : Vertex) : ℕ := ∑ u, P.flow v u
def inflow (v : Vertex) : ℕ := ∑ u, P.flow u v
def volume : ℕ := ∑ u, ∑ v, P.flow u v
def injected : ℕ := ∑ v, P.injection v
def congestion (e : Sym2 Vertex) : ℕ := ∑ i, if e ∈ (P.walk i).edges then 1 else 0
def incidentCount (v : Vertex) : ℕ :=
  ∑ i, if P.start i = v ∨ P.finish i = v then 1 else 0

theorem outflow_eq (v : Vertex) : P.outflow v = ∑ i, departures (P.walk i) v := by
  simp only [outflow, flow, departures]
  rw [Finset.sum_comm]

theorem inflow_eq (v : Vertex) : P.inflow v = ∑ i, arrivals (P.walk i) v := by
  simp only [inflow, flow, arrivals]
  rw [Finset.sum_comm]

/-- Exact conservation, including both kinds of endpoints. -/
theorem balance (v : Vertex) : P.outflow v + P.absorption v = P.inflow v + P.injection v := by
  rw [P.outflow_eq, P.inflow_eq]
  simp only [absorption, injection, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => walk_balance (P.walk i) v)

omit [Fintype Vertex] in
theorem flow_le_congestion (hpath : ∀ i, (P.walk i).IsPath) (a b : Vertex) :
    P.flow a b ≤ P.congestion s(a, b) := by
  exact Finset.sum_le_sum fun i _ => arcCount_le_edgeIndicator (P.walk i) (hpath i) a b

omit [Fintype Vertex] in
theorem flow_le {C : ℕ} (hpath : ∀ i, (P.walk i).IsPath)
    (hcongestion : ∀ e, P.congestion e ≤ C) (a b : Vertex) : P.flow a b ≤ C :=
  (P.flow_le_congestion hpath a b).trans (hcongestion s(a, b))

omit [Fintype Vertex] in
theorem flow_zero_of_not_adj (a b : Vertex) (hnot : ¬G.Adj a b) : P.flow a b = 0 := by
  exact Finset.sum_eq_zero fun i _ => arcCount_zero_of_not_adj (P.walk i) a b hnot

omit [Fintype Vertex] in
theorem flow_zero_from_blue (blue : Set Vertex) (hblue : ∀ i, NoBlueTail blue (P.walk i))
    (a b : Vertex) (ha : a ∈ blue) : P.flow a b = 0 := by
  exact Finset.sum_eq_zero fun i _ => arcCount_zero_from_blue (P.walk i) blue (hblue i) a b ha

theorem volume_eq : P.volume = ∑ i, (P.walk i).length := by
  change (∑ u, P.outflow u) = _
  simp_rw [P.outflow_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => total_departures (P.walk i))

theorem volume_le {H : ℕ} (hlength : ∀ i, (P.walk i).length ≤ H) :
    P.volume ≤ H * Fintype.card Index := by
  rw [P.volume_eq]
  calc
    (∑ i, (P.walk i).length) ≤ ∑ _i : Index, H := Finset.sum_le_sum (fun i _ => hlength i)
    _ = H * Fintype.card Index := by simp [Nat.mul_comm]

theorem injected_eq : P.injected = Fintype.card Index := by
  simp only [injected, injection]
  rw [Finset.sum_comm]
  simp

theorem mass_le {H : ℕ} (hlength : ∀ i, (P.walk i).length ≤ H) :
    P.volume + P.injected ≤ (H + 1) * Fintype.card Index := by
  rw [P.injected_eq]
  have hh := P.volume_le hlength
  nlinarith

omit [Fintype Vertex] in
theorem absorption_zero_outside (blue : Set Vertex) (hfinish : ∀ i, P.finish i ∈ blue)
    (v : Vertex) (hv : v ∉ blue) : P.absorption v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : P.finish i ≠ v := fun he => hv (he ▸ hfinish i)
  simp [hne]

/-- At nonblue vertices, the unit-path pseudoflow has exactly zero defect. -/
theorem conservative_outside (blue : Set Vertex) (hfinish : ∀ i, P.finish i ∈ blue)
    (v : Vertex) (hv : v ∉ blue) : P.outflow v = P.inflow v + P.injection v := by
  have hh := P.balance v
  rw [P.absorption_zero_outside blue hfinish v hv, Nat.add_zero] at hh
  exact hh

omit [Fintype Vertex] in
theorem injection_zero_outside (red : Set Vertex) (hstart : ∀ i, P.start i ∈ red)
    (v : Vertex) (hv : v ∉ red) : P.injection v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hne : P.start i ≠ v := fun he => hv (he ▸ hstart i)
  simp [hne]

/-- The objective from Appendix A.2, evaluated on the natural-valued
path-induced flow and then embedded into the reals. -/
noncomputable def objective (blue : Set Vertex) (H : ℕ) : ℝ := by
  classical
  exact (∑ v, if v ∈ blue then 0 else
    |(P.outflow v : ℝ) - (P.inflow v : ℝ) - (P.injection v : ℝ)|) +
    (P.volume : ℝ) / (8 * H) - (P.injected : ℝ) / 2

theorem objective_eq (blue : Set Vertex) (H : ℕ) (hfinish : ∀ i, P.finish i ∈ blue) :
    P.objective blue H = (P.volume : ℝ) / (8 * H) - (Fintype.card Index : ℝ) / 2 := by
  classical
  unfold objective
  rw [show (∑ v, if v ∈ blue then (0 : ℝ) else
      |(P.outflow v : ℝ) - (P.inflow v : ℝ) - (P.injection v : ℝ)|) = 0 by
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with hv
    · rfl
    · rw [P.conservative_outside blue hfinish v hv, Nat.cast_add]
      simp]
  simp [P.injected_eq]

/-- The comparator objective bound is derived from the actual graph paths,
not posited as an optimization hypothesis. -/
theorem objective_le (blue : Set Vertex) {H : ℕ} (hH : 0 < H)
    (hfinish : ∀ i, P.finish i ∈ blue) (hlength : ∀ i, (P.walk i).length ≤ H) :
    P.objective blue H ≤ -3 * (Fintype.card Index : ℝ) / 8 := by
  rw [P.objective_eq blue H hfinish]
  have hvol : (P.volume : ℝ) ≤ (H : ℝ) * (Fintype.card Index : ℝ) := by
    exact_mod_cast P.volume_le hlength
  have hpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hdiv : (P.volume : ℝ) / (8 * H) ≤ (Fintype.card Index : ℝ) / 8 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * H)).mpr
    nlinarith
  linarith

omit [Fintype Vertex] in
/-- Injectively selecting original path copies and only deleting edges
cannot increase path congestion. -/
theorem congestion_le_of_injective_selection
    {Selected : Type*} [Fintype Selected] (Q : Family G Selected)
    (pick : Selected → Index) (hinjective : Function.Injective pick)
    (hedges : ∀ i e, e ∈ (Q.walk i).edges → e ∈ (P.walk (pick i)).edges)
    (e : Sym2 Vertex) : Q.congestion e ≤ P.congestion e := by
  classical
  let f : {i // e ∈ (Q.walk i).edges} → {j // e ∈ (P.walk j).edges} :=
    fun i => ⟨pick i.val, hedges i.val e i.property⟩
  have hf : Function.Injective f := by
    intro i j heq
    apply Subtype.ext
    exact hinjective (congrArg Subtype.val heq)
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_subtype, Finset.card_filter, congestion] using hh

omit [Fintype Vertex] in
/-- Restricting a family of incidences cannot increase the number starting
at any vertex. -/
theorem injection_le_of_restriction {Incidence : Type*} [Fintype Incidence]
    (origin : Incidence → Vertex) (keep : Incidence → Prop) [DecidablePred keep]
    (Q : Family G {i // keep i}) (hstart : ∀ i, Q.start i = origin i.val) (v : Vertex) :
    Q.injection v ≤ ∑ i : Incidence, if origin i = v then 1 else 0 := by
  classical
  let f : {i : {i // keep i} // Q.start i = v} → {i : Incidence // origin i = v} :=
    fun i => ⟨i.val.val, (hstart i.val).symm.trans i.property⟩
  have hf : Function.Injective f := by
    intro i j heq
    have hh : i.val.val = j.val.val :=
      congrArg (fun x : {i : Incidence // origin i = v} => x.val) heq
    exact Subtype.ext (Subtype.ext hh)
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_subtype, Finset.card_filter, injection] using hh

end Family

omit [Fintype Vertex] in
/-- From at least `r` incident path copies at each selected vertex, choose
exactly `r` distinct copies there and record the other endpoint. -/
theorem exists_incidence_selection {Remaining Index : Type*}
    [Fintype Remaining] [Fintype Index] (P : Family G Index)
    (embed : Remaining → Vertex) (r : ℕ)
    (hmany : ∀ v, r ≤ P.incidentCount (embed v))
    (hdistinct : ∀ i, P.start i ≠ P.finish i) :
    ∃ pick : Remaining × Fin r → Index, ∃ target : Remaining × Fin r → Vertex,
      (∀ v, Function.Injective (fun j : Fin r => pick (v, j))) ∧
      (∀ i, (embed i.1 = P.start (pick i) ∧ target i = P.finish (pick i)) ∨
        (embed i.1 = P.finish (pick i) ∧ target i = P.start (pick i))) ∧
      (∀ i, embed i.1 ≠ target i) := by
  classical
  have hcard (v : Remaining) : Fintype.card (Fin r) ≤
      Fintype.card {j // P.start j = embed v ∨ P.finish j = embed v} := by
    simpa only [Fintype.card_fin, Fintype.card_subtype, Finset.card_filter,
      Family.incidentCount] using hmany v
  let selected : ∀ v : Remaining, Fin r ↪ {j // P.start j = embed v ∨ P.finish j = embed v} :=
    fun v => Classical.choice (Function.Embedding.nonempty_of_card_le (hcard v))
  let pick : Remaining × Fin r → Index := fun i => (selected i.1 i.2).val
  let target : Remaining × Fin r → Vertex := fun i =>
    if P.start (pick i) = embed i.1 then P.finish (pick i) else P.start (pick i)
  have hselected : ∀ v, Function.Injective (fun j : Fin r => pick (v, j)) := by
    intro v a b heq
    apply (selected v).injective
    exact Subtype.ext heq
  have hends : ∀ i, (embed i.1 = P.start (pick i) ∧ target i = P.finish (pick i)) ∨
      (embed i.1 = P.finish (pick i) ∧ target i = P.start (pick i)) := by
    intro i
    by_cases hs : P.start (pick i) = embed i.1
    · exact Or.inl ⟨hs.symm, by simp [target, hs]⟩
    · have hf : P.finish (pick i) = embed i.1 := (selected i.1 i.2).property.resolve_left hs
      exact Or.inr ⟨hf.symm, by simp [target, hs]⟩
  refine ⟨pick, target, hselected, hends, ?_⟩
  intro i heq
  rcases hends i with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact hdistinct (pick i) ((hs.symm.trans heq).trans ht)
  · exact hdistinct (pick i) (((hs.symm.trans heq).trans ht).symm)

/-- The concrete geometric comparator required in Appendix A.2. -/
structure IsComparator {Index : Type*} [Fintype Index]
    (P : Family G Index) (red blue : Set Vertex) (r H C : ℕ) : Prop where
  start_red : ∀ i, P.start i ∈ red
  finish_blue : ∀ i, P.finish i ∈ blue
  simple : ∀ i, (P.walk i).IsPath
  length_le : ∀ i, (P.walk i).length ≤ H
  no_blue_tail : ∀ i, NoBlueTail blue (P.walk i)
  congestion_le : ∀ e, P.congestion e ≤ C
  injection_le : ∀ v, P.injection v ≤ r

omit [Fintype Vertex] [DecidableEq Vertex] in
/-- Reorienting a path changes neither its length nor its undirected edges. -/
theorem oriented_path {u v : Vertex} (p : G.Walk u v) (hp : p.IsPath)
    (a b : Vertex) (hends : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    ∃ q : G.Walk a b, q.IsPath ∧ q.length = p.length ∧
      (∀ e, e ∈ q.edges ↔ e ∈ p.edges) := by
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, hp, rfl, fun _ => Iff.rfl⟩
  · exact ⟨p.reverse, hp.reverse, by simp, fun _ => by simp⟩

namespace Coloring

/-- `true` means red and `false` means blue. -/
def Eligible {Incidence : Type*} (color : Vertex → Bool)
    (origin target : Incidence → Vertex) (i : Incidence) : Prop :=
  color (origin i) = true ∧ color (target i) = false

instance eligibleDecidable {Incidence : Type*} (color : Vertex → Bool)
    (origin target : Incidence → Vertex) : DecidablePred (Eligible color origin target) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

omit [Fintype Vertex] [DecidableEq Vertex] in
/-- The constructed comparator's integer cardinality is exactly the sum
of the retained-incidence indicators used in the expectation calculation. -/
theorem card_eligible_eq_indicators {Incidence : Type*} [Fintype Incidence]
    (color : Vertex → Bool) (origin target : Incidence → Vertex) :
    (Fintype.card {i // Eligible color origin target i} : ℝ) =
      ∑ i, (if color (origin i) = true then (1 : ℝ) else 0) *
        (if color (target i) = false then (1 : ℝ) else 0) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases ho : color (origin i) <;> cases ht : color (target i) <;>
    simp [Eligible, ho, ht]

omit [Fintype Vertex] in
/-- Selecting `r` incidences at every vertex gives exactly `r` possible
starts there; the source and vertices outside the selected set give zero. -/
theorem incidence_count_at {Remaining : Type*} [Fintype Remaining] [DecidableEq Remaining]
    (embed : Remaining → Vertex) (hinjective : Function.Injective embed) (r : ℕ) (v : Remaining) :
    (∑ i : Remaining × Fin r, if embed i.1 = embed v then 1 else 0) = r := by
  rw [Fintype.sum_prod_type]
  simp [hinjective.eq_iff]

omit [Fintype Vertex] in
theorem incidence_count_le {Remaining : Type*} [Fintype Remaining] [DecidableEq Remaining]
    (embed : Remaining → Vertex) (hinjective : Function.Injective embed) (r : ℕ) (v : Vertex) :
    (∑ i : Remaining × Fin r, if embed i.1 = v then 1 else 0) ≤ r := by
  by_cases hv : ∃ u, embed u = v
  · obtain ⟨u, rfl⟩ := hv
    exact le_of_eq (incidence_count_at embed hinjective r u)
  · have hne : ∀ u, embed u ≠ v := by simpa using hv
    simp [hne]

omit [Fintype Vertex] [DecidableEq Vertex] in
/-- Distinct selected copies at each original vertex give the local
injectivity premise in `pick_injective_on_eligible`. -/
theorem local_injective_of_selected_copies {Remaining Index : Type*}
    (embed : Remaining → Vertex) (hinjective : Function.Injective embed) (r : ℕ)
    (pick : Remaining × Fin r → Index)
    (hselected : ∀ v, Function.Injective (fun j : Fin r => pick (v, j))) :
    ∀ i j, pick i = pick j → embed i.1 = embed j.1 → i = j := by
  rintro ⟨v, a⟩ ⟨w, b⟩ hpick horigin
  have heq : v = w := hinjective horigin
  subst w
  have hab : a = b := hselected v hpick
  subst b
  rfl

omit [Fintype Vertex] [DecidableEq Vertex] in
/-- A path selected at both endpoints cannot survive both selections after
red/blue orientation. The within-origin condition expresses selecting
distinct original path copies at each vertex. -/
theorem pick_injective_on_eligible {Incidence Index : Type*}
    (left right : Index → Vertex) (pick : Incidence → Index)
    (origin target : Incidence → Vertex) (color : Vertex → Bool)
    (hends : ∀ i, (origin i = left (pick i) ∧ target i = right (pick i)) ∨
      (origin i = right (pick i) ∧ target i = left (pick i)))
    (hlocal : ∀ i j, pick i = pick j → origin i = origin j → i = j) :
    Function.Injective (fun i : {i // Eligible color origin target i} => pick i.val) := by
  intro i j hpick
  apply Subtype.ext
  have hi := i.property
  have hj := j.property
  rcases hends i.val with ⟨hil, hir⟩ | ⟨hir, hil⟩ <;>
    rcases hends j.val with ⟨hjl, hjr⟩ | ⟨hjr, hjl⟩
  · exact hlocal i.val j.val hpick (hil.trans ((congrArg left hpick).trans hjl.symm))
  · have he : origin i.val = target j.val := hil.trans ((congrArg left hpick).trans hjl.symm)
    have hc : true = false := hi.1.symm.trans ((congrArg color he).trans hj.2)
    exact Bool.noConfusion hc
  · have he : origin i.val = target j.val := hir.trans ((congrArg right hpick).trans hjr.symm)
    have hc : true = false := hi.1.symm.trans ((congrArg color he).trans hj.2)
    exact Bool.noConfusion hc
  · exact hlocal i.val j.val hpick (hir.trans ((congrArg right hpick).trans hjr.symm))

omit [Fintype Vertex] in
/-- From the selected incidences of an undirected short-path packing,
construct the actual red-to-first-blue comparator. Its index type is
precisely the surviving incidences counted in the coloring expectation. -/
theorem exists_comparator_with_uncolored {Incidence Index : Type*}
    [Fintype Incidence] [Fintype Index]
    (P : Family G Index) (origin target : Incidence → Vertex) (pick : Incidence → Index)
    (color : Vertex → Bool) (red blue : Set Vertex) (r H C : ℕ)
    (hpath : ∀ i, (P.walk i).IsPath)
    (hlength : ∀ i, (P.walk i).length ≤ H)
    (hcongestion : ∀ e, P.congestion e ≤ C)
    (hends : ∀ i, (origin i = P.start (pick i) ∧ target i = P.finish (pick i)) ∨
      (origin i = P.finish (pick i) ∧ target i = P.start (pick i)))
    (hlocal : ∀ i j, pick i = pick j → origin i = origin j → i = j)
    (hcount : ∀ v, (∑ i : Incidence, if origin i = v then 1 else 0) ≤ r)
    (hred : ∀ i, Eligible color origin target i → origin i ∈ red)
    (hblue : ∀ i, Eligible color origin target i → target i ∈ blue) :
    ∃ Q : Family G {i // Eligible color origin target i},
      (∀ i, Q.start i = origin i.val) ∧
      IsComparator Q red blue r H C := by
  classical
  have hselected : ∀ i : {i // Eligible color origin target i},
      ∃ b, b ∈ blue ∧ ∃ q : G.Walk (origin i.val) b,
        q.IsPath ∧ q.length ≤ H ∧
        (∀ e ∈ q.edges, e ∈ (P.walk (pick i.val)).edges) ∧
        NoBlueTail blue q := by
    intro i
    obtain ⟨p, hp, hplen, hpedges⟩ :=
      oriented_path (P.walk (pick i.val)) (hpath (pick i.val))
        (origin i.val) (target i.val) (hends i.val)
    obtain ⟨b, hb, q, hq, hqlen, hqedges, hnoblue⟩ :=
      first_blue_path blue p hp (hblue i.val i.property)
    refine ⟨b, hb, q, hq, hqlen.trans (hplen ▸ hlength (pick i.val)), ?_, hnoblue⟩
    intro e he
    exact (hpedges e).mp (hqedges.subset he)
  choose finish hfinish walk hsimple hlen hedges hno using hselected
  let Q : Family G {i // Eligible color origin target i} :=
    ⟨fun i => origin i.val, finish, walk⟩
  have hinjective := pick_injective_on_eligible P.start P.finish pick origin target color hends hlocal
  refine ⟨Q, fun _ => rfl, ?_⟩
  refine ⟨fun i => hred i.val i.property, hfinish, hsimple, hlen, hno, ?_, ?_⟩
  · intro e
    exact (P.congestion_le_of_injective_selection Q (fun i => pick i.val) hinjective hedges e).trans
      (hcongestion e)
  · intro v
    exact (Family.injection_le_of_restriction origin (Eligible color origin target) Q
      (fun _ => rfl) v).trans (hcount v)

omit [Fintype Vertex] in
/-- The specialization where every vertex has a red or blue color. For
later hierarchy phases use `exists_comparator_with_uncolored` instead. -/
theorem exists_colored_comparator {Incidence Index : Type*}
    [Fintype Incidence] [Fintype Index]
    (P : Family G Index) (origin target : Incidence → Vertex) (pick : Incidence → Index)
    (color : Vertex → Bool) (r H C : ℕ)
    (hpath : ∀ i, (P.walk i).IsPath)
    (hlength : ∀ i, (P.walk i).length ≤ H)
    (hcongestion : ∀ e, P.congestion e ≤ C)
    (hends : ∀ i, (origin i = P.start (pick i) ∧ target i = P.finish (pick i)) ∨
      (origin i = P.finish (pick i) ∧ target i = P.start (pick i)))
    (hlocal : ∀ i j, pick i = pick j → origin i = origin j → i = j)
    (hcount : ∀ v, (∑ i : Incidence, if origin i = v then 1 else 0) ≤ r) :
    ∃ Q : Family G {i // Eligible color origin target i},
      (∀ i, Q.start i = origin i.val) ∧
      IsComparator Q {v | color v = true} {v | color v = false} r H C :=
  exists_comparator_with_uncolored P origin target pick color _ _ r H C hpath hlength
    hcongestion hends hlocal hcount (fun _ hi => hi.1) (fun _ hi => hi.2)

end Coloring

/-- All analytic comparator bounds, derived from its concrete paths. -/
theorem IsComparator.flow_bounds {Index : Type*} [Fintype Index]
    {P : Family G Index} {red blue : Set Vertex} {r H C : ℕ}
    (h : IsComparator P red blue r H C) (hH : 0 < H) :
    (∀ a b, P.flow a b ≤ C) ∧
    (∀ a b, ¬G.Adj a b → P.flow a b = 0) ∧
    (∀ a b, a ∈ blue → P.flow a b = 0) ∧
    (∀ v, v ∉ red → P.injection v = 0) ∧
    P.volume + P.injected ≤ (H + 1) * Fintype.card Index ∧
    P.objective blue H ≤ -3 * (Fintype.card Index : ℝ) / 8 := by
  exact ⟨P.flow_le h.simple h.congestion_le,
    P.flow_zero_of_not_adj, P.flow_zero_from_blue blue h.no_blue_tail,
    P.injection_zero_outside red h.start_red, P.mass_le h.length_le,
    P.objective_le blue hH h.finish_blue h.length_le⟩

end Congest.PathComparator
