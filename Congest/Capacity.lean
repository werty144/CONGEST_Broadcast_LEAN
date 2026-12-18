import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

/-!
# Capacity-limited queue execution and rejection

This file checks the coupling used for the capped walk and acknowledgement
stages. A round forms an ordered queue on each directed edge, sends its first
`B` entries, and records the queue length before truncation. The state update
is arbitrary, so it may include the immutable predecessor records.

The theorems concern this explicit cap operation. They do not assume that an
unproved high-level sampling algorithm is correct.
-/

namespace Congest.Capacity

variable {Edge Message State : Type*}

/-- The actual first-`B` transmission rule in Algorithms 3 and 4. -/
def cap (B : ℕ) (queues : Edge → List Message) : Edge → List Message :=
  fun e => (queues e).take B

theorem cap_length_le (B : ℕ) (queues : Edge → List Message) (e : Edge) :
    ((cap B queues) e).length ≤ B := by
  simp [cap]

theorem cap_eq_of_within {B : ℕ} {queues : Edge → List Message}
    (hbound : ∀ e, (queues e).length ≤ B) : cap B queues = queues := by
  funext e
  exact List.take_of_length_le (hbound e)

/-- If no pre-truncation queue exceeds `B`, no message is discarded. -/
theorem no_discard_of_no_overflow {B : ℕ} {queues : Edge → List Message}
    (hpass : ¬∃ e, B < (queues e).length) : cap B queues = queues := by
  apply cap_eq_of_within
  intro e
  exact Nat.le_of_not_gt (fun h => hpass ⟨e, h⟩)

/-- Bounding the number of distinct tokens that ever use an edge also
bounds any one queue of distinct token identifiers on that edge. The same
lemma applies to walk requests, acknowledgements, and installed path IDs. -/
theorem queue_length_le_of_distinct_users [DecidableEq Message]
    (queue : List Message) (users : Finset Message) (B : ℕ)
    (hunique : queue.Nodup) (husers : ∀ m ∈ queue, m ∈ users)
    (hbound : users.card ≤ B) : queue.length ≤ B := by
  calc
    queue.length = queue.toFinset.card := (List.toFinset_card_of_nodup hunique).symm
    _ ≤ users.card := Finset.card_le_card (by
      intro m hm
      exact husers m (List.mem_toFinset.mp hm))
    _ ≤ B := hbound

/-- Finite synchronous execution with a common initial state. -/
def run (step : ℕ → State → State) (initial : State) : ℕ → State
  | 0 => initial
  | t + 1 => step t (run step initial t)

/-- Unlimited and capped executions use the same queue-generation and
state-update functions, hence the same random choices when those functions
are obtained by fixing a random tape. -/
def unlimitedStep (queues : ℕ → State → Edge → List Message)
    (update : ℕ → State → (Edge → List Message) → State) (t : ℕ) (s : State) : State :=
  update t s (queues t s)

def cappedStep (B : ℕ) (queues : ℕ → State → Edge → List Message)
    (update : ℕ → State → (Edge → List Message) → State) (t : ℕ) (s : State) : State :=
  update t s (cap B (queues t s))

/-- On the event that every unlimited queue fits, the coupled capped
execution agrees with it at every time through `T`. -/
theorem capped_eq_unlimited_of_unlimited_bounds
    (B : ℕ) (queues : ℕ → State → Edge → List Message)
    (update : ℕ → State → (Edge → List Message) → State) (initial : State) (T : ℕ)
    (hbound : ∀ t < T, ∀ e,
      (queues t (run (unlimitedStep queues update) initial t) e).length ≤ B) :
    ∀ t ≤ T, run (cappedStep B queues update) initial t =
      run (unlimitedStep queues update) initial t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have hi := ih (by omega)
      simp only [run, cappedStep, unlimitedStep]
      rw [hi, cap_eq_of_within (hbound t (by omega))]

/-- Conversely, passing the check of the *actual* pre-truncation queue
lengths certifies that the capped execution never discarded a message and
agrees with the unlimited one. This direction is used for deterministic
correctness even on atypical random tapes. -/
theorem capped_eq_unlimited_of_capped_bounds
    (B : ℕ) (queues : ℕ → State → Edge → List Message)
    (update : ℕ → State → (Edge → List Message) → State) (initial : State) (T : ℕ)
    (hpass : ∀ t < T, ∀ e,
      (queues t (run (cappedStep B queues update) initial t) e).length ≤ B) :
    ∀ t ≤ T, run (cappedStep B queues update) initial t =
      run (unlimitedStep queues update) initial t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      have hi := ih (by omega)
      change update t (run (cappedStep B queues update) initial t)
          (cap B (queues t (run (cappedStep B queues update) initial t))) =
        update t (run (unlimitedStep queues update) initial t)
          (queues t (run (unlimitedStep queues update) initial t))
      rw [cap_eq_of_within (hpass t (by omega)), hi]

/-- Any invariant proved for the unlimited execution therefore holds in an
accepted capped execution. -/
theorem invariant_of_accepted
    (B : ℕ) (queues : ℕ → State → Edge → List Message)
    (update : ℕ → State → (Edge → List Message) → State) (initial : State) (T : ℕ)
    (Valid : State → Prop)
    (hvalid : Valid (run (unlimitedStep queues update) initial T))
    (hpass : ∀ t < T, ∀ e,
      (queues t (run (cappedStep B queues update) initial t) e).length ≤ B) :
    Valid (run (cappedStep B queues update) initial T) := by
  rw [capped_eq_unlimited_of_capped_bounds B queues update initial T hpass T le_rfl]
  exact hvalid

/-- Global rejection gives every vertex empty output; acceptance retains
the certified output. This is the common branch used by `BuildPhase`. -/
def checkedOutput (accepted : Bool) (empty output : State) : State :=
  if accepted then output else empty

theorem rejected_output (empty output : State) : checkedOutput false empty output = empty := rfl

theorem checkedOutput_valid (accepted : Bool) (empty output : State) (Valid : State → Prop)
    (hempty : Valid empty) (haccepted : accepted = true → Valid output) :
    Valid (checkedOutput accepted empty output) := by
  cases accepted with
  | false => exact hempty
  | true => exact haccepted rfl

end Congest.Capacity
