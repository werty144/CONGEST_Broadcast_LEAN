import Congest.ControlLoop

/-!
The elapsed counter is the length of an actual prefix of the physical
execution, through the first source halt. All prefix choices are extracted
from the original nested program choice tree.
-/

namespace Congest.CompletionTimeline

open NetworkProgram NetworkProgram.Program ControlLoop

universe u
variable {Id : Type u} [Fintype Id] [DecidableEq Id]
variable {Core : View Id → Type u}
variable (bodies : ℕ → Program Id Core Core)
variable (success : ∀ view, Core view → Bool) (charge : ℕ → ℕ)

/-- Remove suffix branches of the actual nested choice tree. -/
def prefixChoices : (total : ℕ) → (loop bodies success charge total).Choices →
    (stop : ℕ) → stop ≤ total → (loop bodies success charge stop).Choices
  | 0, choices, stop, h => by
      have he : stop = 0 := Nat.eq_zero_of_le_zero h
      subst stop
      exact choices
  | total+1, choices, stop, h =>
      if he : stop = total+1 then by subst stop; exact choices
      else prefixChoices total choices.1 stop (by omega)

theorem prefixChoices_self (total : ℕ) (choices : (loop bodies success charge total).Choices) :
    prefixChoices bodies success charge total choices total (le_refl _) = choices := by
  cases total <;> simp [prefixChoices]

theorem prefixChoices_before (total : ℕ) (choices : (loop bodies success charge (total+1)).Choices)
    (stop : ℕ) (hstop : stop ≤ total) :
    prefixChoices bodies success charge (total+1) choices stop (by omega) =
      prefixChoices bodies success charge total choices.1 stop hstop := by
  simp only [prefixChoices, dif_neg (show stop ≠ total+1 by omega)]

theorem prefixChoices_succ_fst (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (stop : ℕ) (hstop : stop+1 ≤ total) :
    (prefixChoices bodies success charge total choices (stop+1) hstop).1 =
      prefixChoices bodies success charge total choices stop (by omega) := by
  induction total with
  | zero => omega
  | succ total ih =>
      by_cases hs : stop = total
      · subst stop
        rw [prefixChoices_self, prefixChoices_before bodies success charge total choices total (le_refl _),
          prefixChoices_self]
      · have hsmall : stop+1 ≤ total := by omega
        rw [prefixChoices_before bodies success charge total choices (stop+1) hsmall,
          prefixChoices_before bodies success charge total choices stop (by omega)]
        exact ih choices.1 hsmall

variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable (initial : Global G (Memory Core))

def boundary (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (stop : ℕ) (hstop : stop ≤ total) : Global G (Memory Core) :=
  (loop bodies success charge stop).eval G initial
    (prefixChoices bodies success charge total choices stop hstop)

theorem boundary_zero (total : ℕ) (choices : (loop bodies success charge total).Choices) :
    boundary bodies success charge G initial total choices 0 (Nat.zero_le _) = initial := rfl

theorem boundary_end (total : ℕ) (choices : (loop bodies success charge total).Choices) :
    boundary bodies success charge G initial total choices total (le_refl _) =
      (loop bodies success charge total).eval G initial choices := by
  rw [boundary, prefixChoices_self]

theorem boundary_succ (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (stop : ℕ) (hstop : stop+1 ≤ total) :
    boundary bodies success charge G initial total choices (stop+1) hstop =
      (attempt (bodies stop) success (charge stop)).eval G
        (boundary bodies success charge G initial total choices stop (by omega))
        (prefixChoices bodies success charge total choices (stop+1) hstop).2 := by
  unfold boundary
  change (attempt (bodies stop) success (charge stop)).eval G
    ((loop bodies success charge stop).eval G initial
      (prefixChoices bodies success charge total choices (stop+1) hstop).1) _ = _
  rw [prefixChoices_succ_fst]

/-- This is a literal prefix of the interpreter's edge-message transcript. -/
theorem transcript_prefix (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (stop : ℕ) (hstop : stop ≤ total) :
    ∃ suffix : List (RoundTranscript G),
      (loop bodies success charge total).transcript G initial choices =
        (loop bodies success charge stop).transcript G initial
          (prefixChoices bodies success charge total choices stop hstop) ++ suffix := by
  induction total with
  | zero =>
      have hs : stop = 0 := Nat.eq_zero_of_le_zero hstop
      subst stop
      exact ⟨[],rfl⟩
  | succ total ih =>
      by_cases hs : stop = total+1
      · subst stop
        refine ⟨[],?_⟩
        rw [prefixChoices_self, List.append_nil]
      · have hsmall : stop ≤ total := by omega
        obtain ⟨suffix,heq⟩ := ih choices.1 hsmall
        refine ⟨suffix ++ (attempt (bodies total) success (charge total)).transcript G
          ((loop bodies success charge total).eval G initial choices.1) choices.2,?_⟩
        change (loop bodies success charge total).transcript G initial choices.1 ++ _ = _
        rw [heq, prefixChoices_before bodies success charge total choices stop hsmall, List.append_assoc]

/-- Every extracted prefix of a positive-probability execution is itself
a positive-probability execution from the same initial memory. -/
theorem prefix_positive (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (hpositive : 0 < ((loop bodies success charge total).law G initial).weight choices)
    (stop : ℕ) (hstop : stop ≤ total) :
    0 < ((loop bodies success charge stop).law G initial).weight
      (prefixChoices bodies success charge total choices stop hstop) := by
  induction total with
  | zero =>
      have hs : stop = 0 := Nat.eq_zero_of_le_zero hstop
      subst stop
      rwa [prefixChoices_self]
  | succ total ih =>
      by_cases hs : stop = total+1
      · subst stop
        rwa [prefixChoices_self]
      · have hsmall : stop ≤ total := by omega
        rw [prefixChoices_before bodies success charge total choices stop hsmall]
        apply ih choices.1 ?_ hsmall
        change 0 < ((loop bodies success charge total).law G initial).weight choices.1 *
          ((attempt (bodies total) success (charge total)).law G
            ((loop bodies success charge total).eval G initial choices.1)).weight choices.2 at hpositive
        rcases mul_pos_iff.mp hpositive with hp | hn
        · exact hp.1
        · exact False.elim ((not_lt_of_ge
            (((loop bodies success charge total).law G initial).nonneg choices.1)) hn.1)

theorem boundary_elapsed_active (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id) (stop : ℕ) (hstop : stop ≤ total)
    (hactive : ∀ t (ht : t < stop),
      (boundary bodies success charge G initial total choices t (by omega) source).halted = false) :
    (boundary bodies success charge G initial total choices stop hstop source).elapsed =
      (initial source).elapsed + ∑ t ∈ Finset.range stop, charge t := by
  induction stop with
  | zero => simp only [boundary_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
  | succ stop ih =>
      rw [boundary_succ, attempt_elapsed]
      simp only [hactive stop (by omega), Bool.false_eq_true, if_false]
      rw [Finset.sum_range_succ]
      rw [ih (by omega) (fun t ht => hactive t (by omega))]
      omega

theorem boundary_count_active (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id) (stop : ℕ) (hstop : stop ≤ total)
    (hactive : ∀ t (ht : t < stop),
      (boundary bodies success charge G initial total choices t (by omega) source).halted = false) :
    (boundary bodies success charge G initial total choices stop hstop source).attempts =
      (initial source).attempts + stop := by
  induction stop with
  | zero => simp only [boundary_zero, Nat.add_zero]
  | succ stop ih =>
      rw [boundary_succ, attempt_count]
      simp only [hactive stop (by omega), Bool.false_eq_true, if_false]
      rw [ih (by omega) (fun t ht => hactive t (by omega))]
      omega

/-- Once a node halts, every later actual boundary has exactly its old
memory, including its payload buffers and counter. -/
theorem boundary_frozen (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (node : Id) (start stop : ℕ) (horder : start ≤ stop) (hstop : stop ≤ total)
    (hhalted : (boundary bodies success charge G initial total choices start (by omega) node).halted = true) :
    boundary bodies success charge G initial total choices stop hstop node =
      boundary bodies success charge G initial total choices start (by omega) node := by
  induction stop with
  | zero =>
      have hs : start = 0 := Nat.eq_zero_of_le_zero horder
      subst start
      rfl
  | succ stop ih =>
      by_cases hs : start = stop+1
      · subst start
        rfl
      · have hsmall : start ≤ stop := by omega
        have heq := ih hsmall (by omega) hhalted
        rw [boundary_succ, eval_attempt_halted_at G _ success _ _ node (by rw [heq]; exact hhalted),heq]

theorem sourceHalt_exists (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true) :
    ∃ stop, ∃ hstop : stop ≤ total,
      (boundary bodies success charge G initial total choices stop hstop source).halted = true := by
  exact ⟨total,le_refl _,by rw [boundary_end]; exact hfinished⟩

noncomputable def firstSourceHalt (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true) : ℕ := by
  classical
  exact Nat.find (sourceHalt_exists bodies success charge G initial total choices source hfinished)

theorem firstSourceHalt_spec (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true) :
    ∃ hstop : firstSourceHalt bodies success charge G initial total choices source hfinished ≤ total,
      (boundary bodies success charge G initial total choices
        (firstSourceHalt bodies success charge G initial total choices source hfinished) hstop source).halted = true := by
  classical
  exact Nat.find_spec (sourceHalt_exists bodies success charge G initial total choices source hfinished)

theorem firstSourceHalt_le (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true) :
    firstSourceHalt bodies success charge G initial total choices source hfinished ≤ total :=
  (firstSourceHalt_spec bodies success charge G initial total choices source hfinished).choose

theorem firstSourceHalt_halted (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true) :
    (boundary bodies success charge G initial total choices
      (firstSourceHalt bodies success charge G initial total choices source hfinished)
      (firstSourceHalt_le bodies success charge G initial total choices source hfinished) source).halted = true :=
  (firstSourceHalt_spec bodies success charge G initial total choices source hfinished).choose_spec

theorem firstSourceHalt_active_before (total : ℕ) (choices : (loop bodies success charge total).Choices)
    (source : Id)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true)
    (stop : ℕ) (hstop : stop < firstSourceHalt bodies success charge G initial total choices source hfinished) :
    (boundary bodies success charge G initial total choices stop
      (le_trans (Nat.le_of_lt hstop) (firstSourceHalt_le bodies success charge G initial total choices source hfinished)) source).halted = false := by
  classical
  apply Bool.eq_false_iff.mpr
  intro hh
  have hle := Nat.find_min' (sourceHalt_exists bodies success charge G initial total choices source hfinished)
    (show ∃ hs : stop ≤ total,
      (boundary bodies success charge G initial total choices stop hs source).halted = true from ⟨_,hh⟩)
  change firstSourceHalt bodies success charge G initial total choices source hfinished ≤ stop at hle
  omega

/-- The final source counter is precisely the actual transcript length
through its first successful attempt, plus the already completed setup. -/
theorem elapsed_eq_firstSourceHalt_transcript
    (total : ℕ) (choices : (loop bodies success charge total).Choices) (source : Id)
    (hcharge : ∀ t < total, (bodies t).rounds ≤ charge t)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true) :
    ((loop bodies success charge total).eval G initial choices source).elapsed =
      (initial source).elapsed +
        ((loop bodies success charge
          (firstSourceHalt bodies success charge G initial total choices source hfinished)).transcript G initial
          (prefixChoices bodies success charge total choices
            (firstSourceHalt bodies success charge G initial total choices source hfinished)
            (firstSourceHalt_le bodies success charge G initial total choices source hfinished))).length := by
  let stop := firstSourceHalt bodies success charge G initial total choices source hfinished
  have hs : stop ≤ total := firstSourceHalt_le bodies success charge G initial total choices source hfinished
  have hh := firstSourceHalt_halted bodies success charge G initial total choices source hfinished
  have hf := boundary_frozen bodies success charge G initial total choices source stop total hs (le_refl _) hh
  rw [boundary_end] at hf
  rw [hf, Program.transcript_length, loop_rounds bodies success charge stop
    (fun t ht => hcharge t (lt_of_lt_of_le ht hs))]
  exact boundary_elapsed_active bodies success charge G initial total choices source stop hs
    (fun t ht => firstSourceHalt_active_before bodies success charge G initial total choices source hfinished t ht)

/-- Given synchronized halt flags and the proved payload invariant, the
literal transcript prefix above is a completion prefix for every vertex. -/
theorem completion_prefix
    (total : ℕ) (choices : (loop bodies success charge total).Choices) (source : Id)
    (Ready : ∀ node, Core (view G node) → Prop)
    (hcharge : ∀ t < total, (bodies t).rounds ≤ charge t)
    (hfinished : ((loop bodies success charge total).eval G initial choices source).halted = true)
    (hcommon : ∀ stop (hs : stop ≤ total) node,
      (boundary bodies success charge G initial total choices stop hs node).halted =
        (boundary bodies success charge G initial total choices stop hs source).halted)
    (hsafe : ∀ stop (hs : stop ≤ total) node,
      (boundary bodies success charge G initial total choices stop hs node).halted = true →
        Ready node (boundary bodies success charge G initial total choices stop hs node).core) :
    ∃ (stop : ℕ) (hs : stop ≤ total) (suffix : List (RoundTranscript G)),
      (∀ t (ht : t < stop),
        (boundary bodies success charge G initial total choices t (by omega) source).halted = false) ∧
      (∀ node, (boundary bodies success charge G initial total choices stop hs node).halted = true) ∧
      (∀ node, Ready node (boundary bodies success charge G initial total choices stop hs node).core) ∧
      (loop bodies success charge total).eval G initial choices =
        boundary bodies success charge G initial total choices stop hs ∧
      (loop bodies success charge total).transcript G initial choices =
        (loop bodies success charge stop).transcript G initial
          (prefixChoices bodies success charge total choices stop hs) ++ suffix ∧
      ((loop bodies success charge total).eval G initial choices source).elapsed =
        (initial source).elapsed +
          ((loop bodies success charge stop).transcript G initial
            (prefixChoices bodies success charge total choices stop hs)).length := by
  let stop := firstSourceHalt bodies success charge G initial total choices source hfinished
  have hs : stop ≤ total := firstSourceHalt_le bodies success charge G initial total choices source hfinished
  have hh : ∀ node, (boundary bodies success charge G initial total choices stop hs node).halted = true := by
    intro node
    rw [hcommon]
    exact firstSourceHalt_halted bodies success charge G initial total choices source hfinished
  obtain ⟨suffix,htranscript⟩ := transcript_prefix bodies success charge G initial total choices stop hs
  refine ⟨stop,hs,suffix,?_,hh,?_,?_,htranscript,?_⟩
  · exact fun t ht => firstSourceHalt_active_before bodies success charge G initial total choices source hfinished t ht
  · exact fun node => hsafe stop hs node (hh node)
  · funext node
    have hf := boundary_frozen bodies success charge G initial total choices node stop total hs (le_refl _) (hh node)
    rwa [boundary_end] at hf
  · exact elapsed_eq_firstSourceHalt_transcript bodies success charge G initial total choices source hcharge hfinished

end Congest.CompletionTimeline
