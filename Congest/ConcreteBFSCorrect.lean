import Congest.ConcreteBFSWire

/-! A uniform proved BFS implementation, replacing the cited startup premise. -/
namespace Congest.ConcreteBFS

open Bootstrap NetworkProgram NetworkProgram.Program
noncomputable section
universe u
variable {Id : Type u} [Fintype Id] [LinearOrder Id]
variable (G : SimpleGraph Id) [DecidableRel G.Adj] (hG : G.Connected)
variable {bits k : ℕ} (ids : Id ↪ ℕ) (source : Id) (payload : Fin k → Packet bits)

include hG

theorem run_eq_open (time : ℕ) (ht : time ≤ 8*GraphData.radius G source) :
    run G (machine Id bits ids) source payload time = state G ids source payload time := by
  induction time with
  | zero => rfl
  | succ time ih =>
      have hbefore : time < 8*GraphData.radius G source := by omega
      have heq := ih (by omega)
      funext v
      change (if finished (run G (machine Id bits ids) source payload time v) then
        run G (machine Id bits ids) source payload time v else
        update (rawView G v) (run G (machine Id bits ids) source payload time v)
          (fun p => if finished (run G (machine Id bits ids) source payload time (neighbor G v p)) then
            none else some (outgoing ids (rawView G (neighbor G v p))
              (run G (machine Id bits ids) source payload time (neighbor G v p)) (backPort G v p)).encode)) = _
      rw [heq]
      simp only [finished_before G hG ids source payload time _ hbefore,Bool.false_eq_true,if_false]
      exact (state_succ G ids source payload time v).symm

theorem output_at_stop (hn : 2 ≤ Fintype.card Id) (v : Id) :
    output ids (rawView G v) (state G ids source payload (8*GraphData.radius G source) v) =
      canonical G source payload v := by
  have hr := GraphData.radius_pos G hG source hn
  have hd := GraphData.dist_le_radius G source v
  have hav := metadata_at_stop G hG ids source payload hn v
  have hs := metadata_correct G hG ids source payload _ v hav
  have ha : 0 < (state G ids source payload (8*GraphData.radius G source) v).level :=
    (active_iff G hG ids source payload _ v).mpr (by omega)
  have hl := level_depth G hG ids source payload _ v ha
  have hnbr := output_neighbors G ids source payload (8*GraphData.radius G source-1) v
  have htime : 8*GraphData.radius G source-1+1 = 8*GraphData.radius G source := by omega
  rw [htime] at hnbr
  have hneighbors : (state G ids source payload (8*GraphData.radius G source) v).seen.image
      (decodeIdentifier ids (rawView G v).self) = (view G v).neighbors := hnbr
  simp only [output,canonical,hs,hl,hneighbors,state_input]

omit hG G in
theorem machine_correct (e b : ℕ) : Specification (machine Id bits ids) ids e b 8 1024 := by
  intro G adj source k payload
  letI := adj
  intro hG hn hk hids hpacket
  refine ⟨8*GraphData.radius G source,le_rfl,?_,?_,?_⟩
  · intro v
    change finished (run G (machine Id bits ids) source payload _ v) = true
    rw [run_eq_open G hG ids source payload _ le_rfl]
    exact finished_at_stop G hG ids source payload hn v
  · intro v
    change output ids (rawView G v) (run G (machine Id bits ids) source payload _ v) = _
    rw [run_eq_open G hG ids source payload _ le_rfl]
    exact output_at_stop G hG ids source payload hn v
  · intro time ht v p word hword
    change (if finished (run G (machine Id bits ids) source payload time v) then none else
      some (outgoing ids (rawView G v) (run G (machine Id bits ids) source payload time v) p).encode) =
      some word at hword
    rw [run_eq_open G hG ids source payload time (by omega),
      finished_before G hG ids source payload time v ht] at hword
    simp only [Bool.false_eq_true,if_false,Option.some.injEq] at hword
    rw [← hword]
    exact outgoing_word_bound G hG ids source payload e b hn hids hpacket time v p

/-- Uniform startup, proved from the explicit local machine and finite graph facts. -/
def reference (e b : ℕ) : UniformBFSReference.{u} e b where
  roundConstant := 8
  bitConstant := 1024
  round_pos := by decide
  machine := machine
  correct Id _ bits ids _ := machine_correct ids e b

end
end Congest.ConcreteBFS
