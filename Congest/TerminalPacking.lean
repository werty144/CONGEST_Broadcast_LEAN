import Congest.TerminalProjectionInput
import Congest.TerminalProjectionComplete

/-!
The short terminal-packing theorem is proved by finite prefix decomposition,
concrete component routes, and exact multiplicity-preserving reindexing.
-/
namespace Congest.TerminalPacking

open TerminalProjection
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The terminal packing fact used in the broadcast proof, with its
source-path premise supplied by the independent temporal-cut theorem. -/
theorem terminalPacking_of_sourcePaths (G : SimpleGraph V) (source : V) (k tau : ℕ)
    (hTau : 0 < tau) (hpaths : ReferenceReduction.SourcePaths G source k tau) :
    ReferenceReduction.TerminalPacking G source k tau := by
  intro W hsource
  obtain ⟨L,horigin,hcount⟩ := exists_input_lift hpaths W hsource
  exact complete_packing L hTau W hsource (k ⌈/⌉ tau) horigin hcount

end
end Congest.TerminalPacking
