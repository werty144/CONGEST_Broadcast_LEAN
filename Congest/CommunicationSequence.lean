import Congest.Hierarchy

/-!
# Sequential composition of synchronous packet executions

Concatenation runs one fixed-duration block and then the next block. The
knowledge semantics composes exactly, so phase-level delivery yields one
concrete global round-indexed execution.
-/

namespace Congest.Communication

variable {Vertex Packet : Type*}

def concatenate (first second : ℕ → Set (Vertex × Vertex × Packet)) (duration : ℕ)
    (t : ℕ) : Set (Vertex × Vertex × Packet) :=
  if t < duration then first t else second (t - duration)

theorem knowledge_concatenate_before (initial : Set (Vertex × Packet))
    (first second : ℕ → Set (Vertex × Vertex × Packet)) (duration n : ℕ) (hn : n ≤ duration) :
    knowledge initial (concatenate first second duration) n = knowledge initial first n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hlt : n < duration := by omega
      simp only [knowledge, concatenate, if_pos hlt, ih (by omega : n ≤ duration)]

theorem knowledge_concatenate_after (initial : Set (Vertex × Packet))
    (first second : ℕ → Set (Vertex × Vertex × Packet)) (duration n : ℕ) :
    knowledge initial (concatenate first second duration) (duration + n) =
      knowledge (knowledge initial first duration) second n := by
  induction n with
  | zero => simpa only [Nat.add_zero, knowledge] using
      knowledge_concatenate_before initial first second duration duration le_rfl
  | succ n ih =>
      have hnot : ¬duration + n < duration := by omega
      have hs : concatenate first second duration (duration + n) = second n := by
        simp only [concatenate, if_neg hnot, Nat.add_sub_cancel_left]
      change
        knowledge initial (concatenate first second duration) (duration + n) ∪
          {vp | ∃ u, (u, vp.1, vp.2) ∈ concatenate first second duration (duration + n) ∧
            (u, vp.2) ∈ knowledge initial (concatenate first second duration) (duration + n)} =
        knowledge (knowledge initial first duration) second n ∪
          {vp | ∃ u, (u, vp.1, vp.2) ∈ second n ∧
            (u, vp.2) ∈ knowledge (knowledge initial first duration) second n}
      rw [ih, hs]

/-- Phase `count-1` is sent first, followed by phases `count-2,...,0`. -/
def descendingSchedule (schedules : ℕ → ℕ → Set (Vertex × Vertex × Packet))
    (duration : ℕ) : ℕ → ℕ → Set (Vertex × Vertex × Packet)
  | 0 => fun _ => ∅
  | count + 1 => concatenate (schedules count) (descendingSchedule schedules duration count) duration

def runDescending (schedules : ℕ → ℕ → Set (Vertex × Vertex × Packet))
    (duration : ℕ) : ℕ → Set (Vertex × Packet) → Set (Vertex × Packet)
  | 0, initial => initial
  | count + 1, initial =>
      runDescending schedules duration count (knowledge initial (schedules count) duration)

theorem knowledge_descending (schedules : ℕ → ℕ → Set (Vertex × Vertex × Packet))
    (duration count : ℕ) (initial : Set (Vertex × Packet)) :
    knowledge initial (descendingSchedule schedules duration count) (duration * count) =
      runDescending schedules duration count initial := by
  induction count generalizing initial with
  | zero => rfl
  | succ count ih =>
      have ht : duration * (count + 1) = duration + duration * count := by ring
      rw [descendingSchedule, ht, knowledge_concatenate_after, ih]
      rfl

theorem runDescending_correct (schedules : ℕ → ℕ → Set (Vertex × Vertex × Packet))
    (duration : ℕ) (W : ℕ → Set Vertex) (packets : Set Packet) (count : ℕ)
    (hphase : ∀ i < count, ∀ initial,
      Hierarchy.AllKnown (W (i + 1)) packets initial →
        Hierarchy.AllKnown (W i) packets (knowledge initial (schedules i) duration))
    (initial : Set (Vertex × Packet)) (hknown : Hierarchy.AllKnown (W count) packets initial) :
    Hierarchy.AllKnown (W 0) packets (runDescending schedules duration count initial) := by
  induction count generalizing initial with
  | zero => exact hknown
  | succ count ih =>
      apply ih
      · intro i hi
        exact hphase i (Nat.lt_trans hi (Nat.lt_succ_self count))
      · exact hphase count (Nat.lt_succ_self count) initial hknown

theorem descending_preserves (schedules : ℕ → ℕ → Set (Vertex × Vertex × Packet))
    (duration count : ℕ) (P : Set (Vertex × Vertex × Packet) → Prop)
    (hempty : P ∅) (hphase : ∀ i < count, ∀ t, P (schedules i t)) (t : ℕ) :
    P (descendingSchedule schedules duration count t) := by
  induction count generalizing t with
  | zero => exact hempty
  | succ count ih =>
      unfold descendingSchedule concatenate
      split_ifs
      · exact hphase count (Nat.lt_succ_self count) t
      · exact ih (fun i hi => hphase i (Nat.lt_trans hi (Nat.lt_succ_self count))) _

end Congest.Communication
