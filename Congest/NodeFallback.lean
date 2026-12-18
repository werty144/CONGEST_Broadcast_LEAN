import Congest.NodePayload
import Congest.GraphData
import Congest.Benchmark

/-!
# A concrete deterministic R+k fallback

Once BFS has supplied each node's distance from the source, node v sends
packet p in round p+distance(v), on every incident edge. This is a pipelined
flood with one message per directed edge. The existing payload-buffer code
implements it using one local route record per port. No path or tree is
supplied to the execution; shortest paths appear only in the correctness
proof.
-/

namespace Congest.NodeFallback

open NetworkProgram NodePayload
universe u

structure Seed (k bits : ℕ) : Type u where
  depth : ℕ
  payload : Option (Fin k → Value bits)

abbrev Input (Id : Type u) (k bits : ℕ) : View Id → Type u := fun _ => Seed k bits

def record (depth : ℕ) : Record := ⟨0,0,depth,0,1⟩

def prepare {Id : Type u} (k bits : ℕ) (view : View Id) (seed : Seed k bits) :
    NodeState Id k bits view where
  records _ := [record seed.depth]
  cap := 1
  clock := 0
  known p := seed.payload.map (fun values => values p)

variable {Id : Type u} [Fintype Id] [LinearOrder Id]

def program (k bits R : ℕ) : Program Id (Input Id k bits) (NodeState Id k bits) :=
  (Program.local (prepare k bits)).seq (NodePayload.run k bits (R+k))

variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable (source : Id) (k bits : ℕ)

noncomputable def seed (payload : Fin k → Value bits) : Program.Global G (Input Id k bits) :=
  fun v => ⟨G.dist source v,if v = source then some payload else none⟩

noncomputable def initial (payload : Fin k → Value bits) : Program.Global G (NodeState Id k bits) :=
  fun v => prepare k bits (Program.view G v) (seed G source k bits payload v)

def messages (t : ℕ) : Set (Id × Id × Fin k) :=
  {m | G.Adj m.1 m.2.1 ∧ t = m.2.2.val+G.dist source m.1}

theorem records_for (payload : Fin k → Value bits) :
    RecordsFor G (initial G source k bits payload) (messages G source k) := by
  intro t v port p
  have hadj := Program.port_adj G v port
  simp only [Scheduled,atTime,initial,prepare,List.mem_singleton,exists_eq_left,
    record,Nat.mod_one,Nat.div_one,Pipeline.sendRound,one_mul,add_zero,messages,
    Set.mem_setOf_eq,hadj,true_and,seed]

theorem initial_known (payload : Fin k → Value bits) :
    Known G (initial G source k bits payload) = {vp : Id × Fin k | vp.1 = source} := by
  ext ⟨v,p⟩
  by_cases h : v = source <;> simp [Known,initial,prepare,seed,h]

theorem initial_correct (payload : Fin k → Value bits) :
    Correct G (initial G source k bits payload) payload := by
  intro v p value h
  by_cases hv : v = source
  · simpa [initial,prepare,seed,hv] using h.symm
  · simp [initial,prepare,seed,hv] at h

theorem prefix_distance (hG : G.Connected) {v : Id} (walk : G.Walk source v)
    (hlen : walk.length = G.dist source v) (j : ℕ) (hj : j ≤ walk.length) :
    G.dist source (walk.getVert j) = j := by
  have hleft := G.dist_le (walk.take j)
  have hright := G.dist_le (walk.drop j)
  rw [SimpleGraph.Walk.take_length,min_eq_left hj] at hleft
  rw [SimpleGraph.Walk.drop_length] at hright
  have ht : G.dist source v ≤ G.dist source (walk.getVert j)+G.dist (walk.getVert j) v :=
    hG.dist_triangle
  rw [← hlen] at ht
  omega

theorem schedule_broadcast (hG : G.Connected) (R : ℕ) (hR : ∀ v, G.dist source v ≤ R) :
    Hierarchy.AllKnown Set.univ Set.univ
      (Communication.knowledge {vp : Id × Fin k | vp.1 = source} (messages G source k) (R+k)) := by
  intro v _hv packet _hp
  obtain ⟨walk,hlen⟩ := hG.exists_walk_length_eq_dist source v
  have h := Communication.pipeline_delivers_packet
    {vp : Id × Fin k | vp.1 = source} (messages G source k)
    walk.getVert packet 1 packet.val walk.length R k (fun _ => 0)
    (fun _ _ => by norm_num) (by simp)
    (fun j hj => by
      refine ⟨walk.adj_getVert_succ hj,?_⟩
      rw [prefix_distance G source hG walk hlen j hj.le]
      simp only [Pipeline.sendRound,one_mul,add_zero])
    (hlen.trans_le (hR v)) packet.isLt
  simpa only [one_mul,SimpleGraph.Walk.getVert_length] using h

/-- The fallback's actual node programs deliver every original packet
value on every execution, within R+k physical rounds. -/
theorem correct (hG : G.Connected) (R : ℕ) (hR : ∀ v, G.dist source v ≤ R)
    (payload : Fin k → Value bits) (choices : (program (Id := Id) k bits R).Choices) :
    ∀ v packet, ((program k bits R).eval G (seed G source k bits payload) choices v).known packet =
      some (payload packet) := by
  change ∀ v packet, ((NodePayload.run k bits (R+k)).eval G
    (initial G source k bits payload) choices.2 v).known packet = some (payload packet)
  apply NodePayload.run_delivers G (initial G source k bits payload) payload
    (initial_correct G source k bits payload) (fun _ => rfl) (messages G source k)
    (fun _ _ _ _ h => h.1)
    (fun t u v p q hp hq => Fin.ext (by
      have he : p.val+G.dist source u = q.val+G.dist source u := hp.2.symm.trans hq.2
      exact Nat.add_right_cancel he))
    (records_for G source k bits payload) (R+k)
  rw [initial_known]
  exact schedule_broadcast G source k hG R hR

theorem rounds (R : ℕ) : (program (Id := Id) k bits R).rounds = R+k := by
  simp only [program,Program.rounds,NodePayload.run_rounds,Nat.zero_add]

theorem bits_bound (R : ℕ) : (program (Id := Id) k bits R).maxBits ≤ Nat.clog 2 k+bits := by
  simpa only [program,Program.maxBits,Nat.zero_max] using
    NodePayload.run_bits (Id := Id) k bits (R+k)

theorem deterministic (R : ℕ) : Benchmark.Deterministic (program (Id := Id) k bits R) := by
  constructor
  · trivial
  · change Benchmark.Deterministic ((NodePayload.program k bits).iterate (R+k))
    have h : ∀ t, Benchmark.Deterministic ((NodePayload.program (Id := Id) k bits).iterate t) := by
      intro t
      induction t with
      | zero => trivial
      | succ t ih => exact ⟨ih,True.intro⟩
    exact h _

theorem admissible (hG : G.Connected) (R linkBits : ℕ) (hR : ∀ v, G.dist source v ≤ R)
    (hbits : Nat.clog 2 k+bits ≤ linkBits) :
    Benchmark.Admissible G source k bits linkBits (R+k) := by
  refine ⟨Input Id k bits,NodeState Id k bits,
    (fun view payload => ⟨G.dist source view.self,payload⟩),
    (fun _ state => state.known),program k bits R,deterministic k bits R,
    (rounds k bits R).le,(bits_bound k bits R).trans hbits,?_⟩
  intro payload choices v packet
  exact correct G source k bits hG R hR payload choices v packet

end Congest.NodeFallback
