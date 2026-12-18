import Congest.ConcreteBFSGraph

/-! Exact local recurrences of the indefinitely running startup machine. -/

namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
open scoped BigOperators
noncomputable section

universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj]
variable {bits k : ℕ} (ids : Id ↪ ℕ) (source : Id) (payload : Fin k → Packet bits)

abbrev state (time : ℕ) (v : Id) : Memory Id bits (rawView G v).ports :=
  run G (openMachine Id bits ids) source payload time v

def inbox (time : ℕ) (v : Id) (p : Fin (rawView G v).ports) : Message :=
  outgoing ids (rawView G (neighbor G v p))
    (state G ids source payload time (neighbor G v p)) (backPort G v p)

theorem state_zero (v : Id) : state G ids source payload 0 v =
    initial (rawView G v) (inputAt source payload v) := rfl

theorem state_succ (time : ℕ) (v : Id) : state G ids source payload (time+1) v =
    update (rawView G v) (state G ids source payload time v)
      (fun p => some (inbox G ids source payload time v p).encode) := rfl

theorem state_input (time : ℕ) (v : Id) :
    (state G ids source payload time v).input = inputAt source payload v := by
  induction time with
  | zero => rfl
  | succ time ih => simpa only [state_succ,update] using ih

theorem state_clock (time : ℕ) (v : Id) :
    (state G ids source payload time v).clock = time := by
  induction time with
  | zero => rfl
  | succ time ih => simpa only [state_succ,update,ih]

theorem state_level_step (time : ℕ) (v : Id) :
    (state G ids source payload (time+1) v).level =
      (activate (state G ids source payload time v).level
        (state G ids source payload time v).parent (inbox G ids source payload time v)).1 := by
  simp only [state_succ,update,Message.fromWire_some]

theorem state_parent_step (time : ℕ) (v : Id) :
    (state G ids source payload (time+1) v).parent =
      (activate (state G ids source payload time v).level
        (state G ids source payload time v).parent (inbox G ids source payload time v)).2 := by
  simp only [state_succ,update,Message.fromWire_some]

theorem state_echo_step (time : ℕ) (v : Id) :
    ((state G ids source payload (time+1) v).count,(state G ids source payload (time+1) v).maximum) =
      echo (state G ids source payload (time+1) v).level
        (state G ids source payload time v).count (state G ids source payload time v).maximum
        (inbox G ids source payload time v) := by
  simp only [state_succ,update,Message.fromWire_some]

theorem state_metadata_step (time : ℕ) (v : Id) :
    (state G ids source payload (time+1) v).metadata =
      discover (rawView G v) (state G ids source payload time v)
        (state G ids source payload (time+1) v).parent
        (state G ids source payload (time+1) v).count
        (state G ids source payload (time+1) v).maximum
        (inbox G ids source payload time v) := by
  simp only [state_succ,update,Message.fromWire_some]

theorem state_seen (time : ℕ) (v : Id) :
    (state G ids source payload (time+1) v).seen =
      Finset.univ.image (fun p => ids (neighbor G v p)) := by
  simp only [state_succ,update,Message.fromWire_some,inbox,outgoing,rawView,view]

theorem output_neighbors (time : ℕ) (v : Id) :
    (output ids (rawView G v) (state G ids source payload (time+1) v)).neighbors =
      (view G v).neighbors := by
  simp only [output,state_seen,Finset.image_image,Function.comp_def,decodeIdentifier_id,neighbor_image]

theorem echo_persists (time : ℕ) (v : Id)
    (hc : 0 < (state G ids source payload time v).count) :
    (state G ids source payload (time+1) v).count = (state G ids source payload time v).count ∧
    (state G ids source payload (time+1) v).maximum = (state G ids source payload time v).maximum := by
  have hh := state_echo_step G ids source payload time v
  simp only [echo,hc,if_true] at hh
  exact Prod.mk.inj hh

theorem echo_persists_later (time : ℕ) (v : Id)
    (hc : 0 < (state G ids source payload time v).count) (extra : ℕ) :
    (state G ids source payload (time+extra) v).count = (state G ids source payload time v).count ∧
    (state G ids source payload (time+extra) v).maximum = (state G ids source payload time v).maximum := by
  induction extra with
  | zero => exact ⟨rfl,rfl⟩
  | succ extra ih =>
      have hh := echo_persists G ids source payload (time+extra) v (by simpa [ih.1] using hc)
      exact ⟨hh.1.trans ih.1,hh.2.trans ih.2⟩

theorem metadata_persists (time : ℕ) (v : Id)
    (hn : 0 < (state G ids source payload time v).metadata.n) :
    (state G ids source payload (time+1) v).metadata = (state G ids source payload time v).metadata := by
  rw [state_metadata_step]
  simp only [discover,hn,if_true]

theorem metadata_persists_later (time : ℕ) (v : Id)
    (hn : 0 < (state G ids source payload time v).metadata.n) (extra : ℕ) :
    (state G ids source payload (time+extra) v).metadata = (state G ids source payload time v).metadata := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
      have hh := metadata_persists G ids source payload (time+extra) v (by simpa [ih] using hn)
      exact hh.trans ih

end
end Congest.ConcreteBFS
