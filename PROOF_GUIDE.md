# Guide to the Lean proof

This development formalizes the argument of Theorem 1.1 of **Optimal Congest Broadcast** and the local message programs that realize it. It uses Lean **4.24.0** and mathlib **v4.24.0**. The nontrivial branch assumes a finite, connected, undirected simple graph with $n\ge2$, a source, and $k\ge1$ packets. The singleton branch is treated separately.

**Entry points.** Start with **`Congest.UniformTheorem.theorem_1_1`** in `Congest/UniformTheorem.lean`. It selects one program family and a common link-width coefficient before the graph, source, and payloads, and includes raw-port bootstrap, synchronization, singleton return, and the actual full wire transcript. `Congest/Main.lean` contains the combined post-bootstrap result: `Main.proved_protocol` proves its guarantees and `Main.theorem_1_1` chooses the accuracy integer before the graph. Both theorem files compile successfully.

## 1. What the theorem measures

The target is an actual stopping time: every node holds the original packet values at a physical transcript prefix. The two quantitative bounds are

$$
T=O(\mathrm{OPT}\log^3 n)\quad\text{with probability at least }1-n^{-\alpha},
\qquad
T=O((\operatorname{diam}(G)+k)\log^3 n)\quad\text{in the worst case}.
$$

The accuracy integer $a$ is chosen so that $\alpha\le a+1$. Constants are explicit and deliberately generous. Fixed exponents bound numeric identifiers, the polynomial packet count, and packet width; `NodeProtocol.program_bit_bound` then bounds every message by a constant times $\lceil\log_2 n\rceil$. `Main.theorem_1_1` imposes both logarithmic lower and upper packet-width bounds and fixes a link-width coefficient large enough for the implemented messages. `Benchmark.OPT` uses that same fixed link alphabet and requires deterministic correctness over all source packet values. The uniform wrapper takes the maximum of the cited startup coefficient and the proved post-startup coefficient.

The program model in `NetworkProgram.lean` separates local code from graph interpretation. A local round reads its own view, memory, and neighbor inbox; the interpreter routes its sends over actual edges. Typed composition, local random draws, framing, and iteration are defined, rather than supplied as correctness assumptions. `CompletionTimeline.lean` connects the controller's elapsed counter to a literal prefix of its interpreted transcript. As in CONGEST, local computation and memory are unrestricted; costs count synchronous communication rounds and message bits.

## 2. Paper-to-code map

| Paper argument | Principal files and checked interfaces |
|---|---|
| Pseudoflow objective and path comparator | `NetworkMatrix`, `PathComparator`, `GraphOptimizer.pathVector_bounds` |
| Regularizer and mirror-prox analysis, Appendix C | `Optimization`, `Regularizer`, `MirrorProx`, `Comparator`, `Pseudoflow` |
| Accurate, finite-precision local optimization | `AccurateSteps`, `ApproximateSteps`, `ComputableSteps`, `ComputableGraph.output_bound`, `NodeOptimizerRefinement` |
| Walk sampling and phase progress, Appendix A.3–A.4 | `Sampling`, `FlowBridge`, `PhaseKernel`, `NodePhaseLawExact`, `NodePhaseExpectation` |
| Installed paths and reverse payload delivery | `FirstArrival`, `PhaseExecution`, `NodePhaseRoutes`, `NodePhaseInstallation`, `NodePayloadDelivery`, `Restorable` |
| Attempts, doubling, and Theorem 1.1 | `NodeAttemptProbability`, `NodeProtocolCorrect`, `NodeProtocolRuntime`, `MainProbability`, `Main`, and `UniformTheorem` |

Earlier mathematical-law modules remain useful intermediate lemmas. The final probability route uses the actual program law; it does not identify a graph-indexed analytical process with an implementation by definition.

## 3. The optimizer's critical chain

`NetworkMatrix` constructs the actual incidence matrix, capacities, and costs. `PathComparator` retains distinct indices for repeated path copies. `GraphOptimizer.pathVector_bounds` proves the comparator's feasibility, mass bound, and negative objective from real graph walks and their congestion.

`Regularizer` proves the scalar entropy/divergence estimates. `MirrorProx` proves differentiability, convexity, nonnegativity, relative Lipschitzness, and the approximate mirror-prox gap. `Comparator` bounds the floored comparator's regularizer cost. `Pseudoflow.local_pseudoflow_bound` combines these estimates, accurate-step errors, averaging, and output rounding to obtain $F(x)\le-X/4$. These are proved results, not axioms asserting the paper's optimization lemmas.

The accurate-step premise is then discharged. `LocalSteps`, `ApproximateSteps`, and `AccurateSteps` analyze alternating coordinate updates and their accumulated errors. `LogApprox.approxLog_correct` certifies a terminating rational series approximation to the real logarithm. `FiniteEvaluation`, `RationalGrids`, and `ComputableSteps` implement finite rational choices and prove the resulting step certificate. `ComputableGraph.output_bound` specializes this complete chain to the graph problem.

`NodeOptimizer`, `NodeOptimizerSetup`, and `NodeOptimizerRefinement.optimizer_output` establish that the node programs' actual sends, inboxes, and updates compute those same indices. `Wire` proves their finite encodings fit logarithmic alphabets. `NodeFlow` exchanges final incident-flow values and supplies the local sampler using exact rational weights. Real numbers occur in the analysis; logarithm evaluation is not an unimplemented exact-real instruction.

## 4. Sampling, truncation, and exact phase coupling

`Sampling.Distribution` is an explicit finite probability distribution: nonnegative weights sum to one. Expectations, products, conditional composition, and complete trajectories are finite sums. `Sampling` proves cumulative visits are bounded by flow capacities, expected undirected-edge crossings are at most eight, sufficient objective decrease yields sufficient success, and independent token edge-use indicators satisfy the required Chernoff and union bounds. It also proves the expected-progress and Markov arguments.

The implementation bridge is substantial. `FlowBridge` preserves the optimizer's objective and maps positive transitions to physical adjacency. `LocalTokenRandom` samples independently at nodes. `LocalRandomness`, `IndependentTrajectories`, `StateTransport`, and `MarkovRestriction` prove equivalence with independent labelled token trajectories, including the creation Bernoulli variables. Auxiliary ideal trajectories remain proof objects after a real queue drops a token.

`WalkExecution`, `LocalWalkProgram`, `LocalTokenRefinement`, and `LocalTokenRun` model sorted capped queues, resident IDs, immutable predecessors, first-arrival stamps, and persistent overflow flags. Their coupling proofs establish exact agreement when the relevant congestion event holds and relate actual acceptance to that event.

The decisive exported equality is **`NodePhaseLaw.outcome_law`**, in `NodePhaseLawExact.lean`: pushing the complete actual phase-choice law through its extracted coloring and trajectories gives exactly `cfg.law`. Optimizer, check, ACK, and keep choices are integrated using their actual normalized laws. `NodePhaseContract.contract` separately proves pointwise agreement of next membership and installed records. `NodePhaseExpectation.expected_count` combines the two, yielding the actual phase's $31/32$ expected contraction under the short-path packing premise.

Correctness statements quantify over **positive-weight executions**. Impossible atoms in a finite choice type need not satisfy a transition's support constraints. This is exact support correctness, not a positive-probability failure allowance: every realizable complete execution delivers; the small failure probability concerns whether an early randomized attempt succeeds before fallback.

## 5. Paths and reverse delivery carry actual values

`FirstArrival` and `TracePaths` prove that immutable first-arrival pointers yield simple paths with strictly decreasing arrival times. Extracted edges were traversed by the originating token. `PhaseExecution` transfers congestion to acknowledgement and finalization routes. `LocalPointerProgram`, `LocalTaggedPointerProgram`, and `NodePhaseRoutes` prove the actual pointer-following loops realize those routes.

Finalization transports each path's successful-trial residue and origin success count; acknowledgements supply its hop distance. `PhaseInstallation` and `NodePhaseInstallation` identify actual local records with the canonical route specification. Slots use supplied numeric node IDs and trial indices, not a globally chosen operational enumeration.

`NodePayload` sends packet indices together with actual packet values and updates real buffers. `NodePayloadDelivery.phase_delivers` proves those records implement the bounded pipeline. The elementary bound $\lceil k/S_v\rceil\le16\widehat\tau$ supplies its packet load. `Restorable` and `NodeAttemptRestoration.success_delivers` restore the successive removed sets by consuming installed tables in reverse order. `NodeProtocolCorrect` proves payload safety, synchronized success, and physical completion.

## 6. Doubling and the precise external assumptions

`NodeAttemptProbability.attempt_failure` applies multiplicative drift to the actual construction loop, then proves its final check and guarded delivery return failure exactly when a non-source member remains. `MainProbability.good_attempts` applies this bound conditionally after every positive outer-loop prefix. `NodeProtocolRuntime` sums the geometric budgets, and `MainProbability.high_probability` compares the successful scale with OPT.

`MainAnalysis.PriorFacts` explicitly leaves these literature inputs to the caller: positive $\tau$; source-to-vertex short paths of sufficient multiplicity; congestion-four terminal path packings for every remaining set; existence of deterministic broadcast; and the lower bound $\tau\le C\,T$ for every admissible deterministic broadcast horizon. `ReferenceReduction` proves their consequences for the initial guess and later guesses. The source-path and terminal-packing contracts correspond to [12, Lemma 8] and the packing in the proof of [12, Theorem 2], as cited in Appendix B.

Bootstrap has a separate, explicitly uniform standard-BFS reference interface in `Bootstrap.lean`: one port-machine family learns the required common parameters and local depths within uniform round and bit bounds. It asserts no new optimizer, sampling, installation, or delivery result.

“No custom axioms” means the checked theorem dependencies introduce no new logical axioms. It does **not** mean these literature contracts have been proved: they are visible hypotheses. Audited probability exports depend only on Lean's usual `propext`, `Classical.choice`, and `Quot.sound`, besides their explicit parameters.

## 7. Deliberate implementation variants

The schedule uses $L=\lceil\log_2 n\rceil$, cap $B=64(L+1)$, $32(a+2)L$ phases, $131072HL$ optimizer iterations, and $L+6$ coordinate alternations. The proved comparisons with natural logarithms preserve the claimed asymptotics. Arithmetic and rounding use rational grids.

Acceptance is stricter than the paper's pseudocode: during the walk, endpoints track distinct incident-edge token IDs and any truncation. A global OR check runs immediately afterward. Accepted phases execute ACK and keep; rejected phases install nothing. Acceptance is proved equivalent to ideal distinct-token congestion at most $B$, which already prevents ACK/keep overflow. `BooleanFlood` replaces tree aggregation/broadcast by one-bit flooding for exactly $2R$ rounds, with the same budget.

Guesses begin at $\max(R,\lceil k/\deg(s)\rceil)$; the path horizon is $4\min(\widehat\tau,n-1)$. At the first guess reaching $R+k$, a proved deterministic payload pipeline provides unconditional fallback. Padding and freezing make stopping and worst-case budgets explicit. The singleton case returns immediately, avoiding division by zero at the source degree.
