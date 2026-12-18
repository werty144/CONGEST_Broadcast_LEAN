import Congest

/-!
Run with `lake env lean Audit.lean` after `lake build`.

The expected reported dependencies are subsets of:
  propext, Classical.choice, Quot.sound

The public closed theorem constructs the graph and BFS certificates.
Its printed type is included to verify that no equivalent theorem premise
remains; logical dependency reports alone do not audit hypotheses.
-/

#print axioms Congest.ClosedTheorem.theorem_1_1
#print axioms Congest.ClosedTheorem.provedPriorFacts
#print axioms Congest.ConcreteBFS.reference
#print axioms Congest.CodingCut.eval_agree_of_record_eq
#print axioms Congest.CodingCut.information_bound
#print axioms Congest.CodingCut.tau_le_fixed_width
#print axioms Congest.ConcreteBenchmark.deterministic_exists
#print axioms Congest.TemporalCuts.cut_superadditive
#print axioms Congest.TemporalCuts.tau_good
#print axioms Congest.ShortSourcePaths.sourcePaths_at_tau
#print axioms Congest.PrefixSystem.System.exists_decomposition
#print axioms Congest.TerminalProjection.assemble_packing
#print axioms Congest.TerminalPacking.terminalPacking_of_sourcePaths
#print axioms Congest.UniformTheorem.theorem_1_1
#print axioms Congest.UniformTheorem.of_post_guarantees
#print axioms Congest.Main.proved_protocol
#print axioms Congest.Main.theorem_1_1
#print axioms Congest.Main.completes
#print axioms Congest.Main.worst_case
#print axioms Congest.MainProbability.high_probability
#print axioms Congest.NodeProtocolCorrect.physical_completion
#print axioms Congest.NodeProtocolCorrect.program_delivers
#print axioms Congest.NodeAttemptRestoration.success_delivers
#print axioms Congest.NodeAttemptProbability.attempt_failure
#print axioms Congest.NodePhaseLaw.outcome_law
#print axioms Congest.NodePhaseContract.exists_contract
#print axioms Congest.NodePhaseExpectation.expected_count
#print axioms Congest.ComputableGraph.output_bound
#print axioms Congest.NodeOptimizerRefinement.optimizer_output
#print axioms Congest.LocalTokenRandom.run_seq_resident_expect
#print axioms Congest.Bootstrap.synchronized_BFS
#print axioms Congest.Bootstrap.bind_expect
#print axioms Congest.Bootstrap.bind_refines
#print axioms Congest.Bootstrap.bind_wire_bound
#print axioms Congest.Bootstrap.singleton_startOrReturn
#print axioms Congest.Benchmark.lower_bound

#check Congest.Main.Guarantees
#check Congest.MainAnalysis.PriorFacts
#check Congest.Bootstrap.UniformBFSReference

#check Congest.ClosedTheorem.theorem_1_1
#check Congest.ClosedTheorem.provedPriorFacts
#check Congest.ConcreteBFS.reference
#check Congest.TerminalPacking.terminalPacking_of_sourcePaths
