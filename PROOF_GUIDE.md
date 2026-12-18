# Guide to the Lean proof

This development formalizes the argument of Theorem 1.1 of **Optimal Congest Broadcast** and the local message programs that realize it. It uses Lean **4.24.0** and mathlib **v4.24.0**. The nontrivial branch assumes a finite, connected, undirected simple graph with $n\ge2$, a source, and $k\ge1$ packets. The singleton branch is treated separately.

**Entry point.** Start with **`Congest.ClosedTheorem.theorem_1_1`** in `Congest/ClosedTheorem.lean`. It selects one program family and a common link-width coefficient before the graph, source, and payloads, and includes raw-port bootstrap, synchronization, singleton return, and the actual full wire transcript. It has no related-work hypotheses. `UniformTheorem` is the modular composition theorem; `Main` contains the post-bootstrap result. Section 8 below explains how every former reference premise is proved.

## 1. What the theorem measures

The target is an actual stopping time: every node holds the original packet values at a physical transcript prefix. The two quantitative bounds are

$$
T=O(\mathrm{OPT}\log^3 n)\quad\text{with probability at least }1-n^{-\alpha},
\qquad
T=O((\operatorname{diam}(G)+k)\log^3 n)\quad\text{in the worst case}.
$$

The accuracy integer $a$ is chosen so that $\alpha\le a+1$. Constants are explicit and deliberately generous. Fixed exponents bound numeric identifiers, the polynomial packet count, and packet width; `NodeProtocol.program_bit_bound` then bounds every message by a constant times $\lceil\log_2 n\rceil$. `Main.theorem_1_1` imposes both logarithmic lower and upper packet-width bounds and fixes a link-width coefficient large enough for the implemented messages. `Benchmark.OPT` uses that same fixed link alphabet and requires deterministic correctness over all source packet values. The closed wrapper uses the maximum of the proved startup coefficient $1024(1+e+b)$ and the proved post-startup coefficient $118+e+b+p$.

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
| Cut lower bound, allowing coding | `TemporalCuts`, `CodingCutRecord`, `CodingCutSlots`, `CodingCut`, `ConcreteBenchmark` |
| Short edge-disjoint source paths | `ResidualVendor`, `ResidualCirculation`, `ResidualPotential`, `ResidualPathLists`, `ShortSourcePathsTau` |
| Terminal packing without a reference premise | `PrefixDecomposition`, `TerminalProjectionComponents`, `TerminalProjectionAssemble`, `TerminalPacking` |
| Explicit startup and final theorem | `ConcreteBFSCorrect`, `ClosedTheorem` |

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

## 6. Doubling and final composition

`NodeAttemptProbability.attempt_failure` applies multiplicative drift to the actual construction loop, then proves its final check and guarded delivery return failure exactly when a non-source member remains. `MainProbability.good_attempts` applies this bound conditionally after every positive outer-loop prefix. `NodeProtocolRuntime` sums the geometric budgets, and `MainProbability.high_probability` compares the successful scale with OPT.

`ReferenceReduction` converts the source-path and terminal-packing facts into the inequalities required by the initial and later guesses. `ClosedTheorem.provedPriorFacts` constructs this entire graph certificate using the temporal-cut parameter, proved source paths, proved terminal packing, and the proved coding lower bound. The deterministic fallback establishes that the minimum defining OPT is attained.

`ConcreteBFS.reference` constructs the uniform startup interface from an explicit local machine. `ClosedTheorem.theorem_1_1` instantiates both interfaces and applies the already checked program-composition theorem. Thus neither `MainAnalysis.PriorFacts` nor `Bootstrap.UniformBFSReference` remains a premise of the public result.

The final theorem has only input-model hypotheses: finite connected simple graph, positive packet count, polynomial identifier and packet-count bounds, and upper/lower logarithmic packet widths. Both its statement and its axiom report are audited. The remaining logical axioms are Lean's usual `propext`, `Classical.choice`, and `Quot.sound`.

## 7. Deliberate implementation variants

The schedule uses $L=\lceil\log_2 n\rceil$, cap $B=64(L+1)$, $32(a+2)L$ phases, $131072HL$ optimizer iterations, and $L+6$ coordinate alternations. The proved comparisons with natural logarithms preserve the claimed asymptotics. Arithmetic and rounding use rational grids.

Acceptance is stricter than the paper's pseudocode: during the walk, endpoints track distinct incident-edge token IDs and any truncation. A global OR check runs immediately afterward. Accepted phases execute ACK and keep; rejected phases install nothing. Acceptance is proved equivalent to ideal distinct-token congestion at most $B$, which already prevents ACK/keep overflow. `BooleanFlood` replaces tree aggregation/broadcast by one-bit flooding for exactly $2R$ rounds, with the same budget.

Guesses begin at $\max(R,\lceil k/\deg(s)\rceil)$; the path horizon is $4\min(\widehat\tau,n-1)$. At the first guess reaching $R+k$, a proved deterministic payload pipeline provides unconditional fallback. Padding and freezing make stopping and worst-case budgets explicit. The singleton case returns immediately, avoiding division by zero at the source degree.

## 8. Proving all former reference premises

### 8.1 Temporal cuts and their finite minimum

Fix distinct vertices $s,t$ and a horizon $H$. A temporal cut is represented by a label $a(v)\in\{0,\ldots,H+1\}$ for each vertex, with $a(s)=0$ and $a(t)=H+1$. A label is the first layer on the source side. Storage arcs require source-side layers of a vertex to form a suffix. An undirected edge contributes

$$
\max\{|a(u)-a(v)|-1,0\}
$$

crossing transmission arcs. `TemporalCutDefs.capacity` sums these nonnegative integers, and `cut` is their minimum over valid labels. `cut_attained` proves this minimum exists. The formal development uses this finite label representation directly; its subsequent information argument refers to the actual program semantics.

`TemporalCuts.tau` is the least $H$ for which every target cut has capacity at least $k$. A simple source-to-target path shows that $H=nk$ suffices: if the total cut capacity were below $k$, every adjacent label gap would be at most $k$, contradicting the required gap $nk+1$ along a path of at most $n-1$ edges. Thus the set of admissible horizons is nonempty. At horizon zero all edge contributions vanish. Since $k>0$ and $n\ge2$, the minimum $\tau$ is positive.

For any label values $x,y$ and split time $A$, the scalar edge contribution satisfies the exact identity

$$
(|x-y|-1)_+
= (|\min(x,A+1)-\min(y,A+1)|-1)_+
+ (|(x-A)_+-(y-A)_+|-1)_+.
$$

Summing and minimizing yields $C_{A+B}\ge C_A+C_B$, hence $C_{qH}\ge qC_H$. These are `cut_superadditive` and `cut_dilate`.

### 8.2 Lower bound for arbitrary coded protocols

Take any admissible deterministic protocol with horizon $H$, link width $w$, and packet width $p$. Its local memories may be arbitrary, its code may be graph-specific, and its messages may be arbitrary encoded functions of its local state. Only the source receives the input vector.

For a valid label function, record every actual encoded message crossing the cut. At round $r$, a directed edge $u\to v$ is recorded exactly when $a(u)\le r$ and $r+1<a(v)$. An absent message is also recorded. Thus one slot has $2^w+1$ possible values. `CodingCutRecord` defines this record recursively for local computation, exchange, and sequential composition; randomized draws are excluded by the deterministic competitor definition.

Structural induction on the actual program proves noninterference: if two initial states agree outside the cut and their cut records agree, their final outside states agree. The exchange case splits each incoming neighbor into an outside sender, whose memory is already equal, or a crossing sender, whose encoded message is in the record. Injectivity of message encoding recovers equality of the actual message. The sequential case uses the exact physical-round offset of the second program.

Two payload vectors agree initially everywhere except possibly the source. Equal records therefore force the target's final memory, and hence its decoded packet vector, to be equal. Since admissibility requires correct decoding for every vector, the map from payload vectors to records is injective. Counting gives

$$
2^{kp}\le (2^w+1)^{\text{slots}}
\le 2^{(w+1)C_H(s,t)},
\qquad kp\le(w+1)C_H(s,t).
$$

`CodingCutSlots` proves that the number of actual record slots is at most the cut capacity, including protocols using fewer than $H$ rounds. This argument covers coding and accounts for silence explicitly.

If $w=cL$, $L=\lceil\log_2 n\rceil$, and $L\le\ell p$, then positive $p$ gives

$$w+1\le(c\ell+1)p.$$

Set $q=c\ell+1$. The information bound implies $k\le qC_H(s,t)$ for every target; cut dilation gives $k\le C_{qH}(s,t)$. Consequently $\tau\le qH$ for every competitor. The explicit fallback is admissible within $R+k$, so the minimum OPT is attained and $\tau\le q\,\mathrm{OPT}$. These conclusions are `CodingCut.tau_le_fixed_width` and `ConcreteBenchmark`.

### 8.3 Short source paths from integral circulation

Fix a target $t$ and $T>0$ with $C_T(s,t)\ge k$. Give every physical directed arc capacity one and cost one. Add a fresh vertex and a return path $t\to\mathrm{fresh}\to s$ of capacity $n+1$ and total cost $-(T+1)$. The zero circulation is feasible. The included finite minimum-cost-flow proof produces an integral optimum together with complementary-slackness potentials.

Write $a$ for its return amount. Conservation and unit outgoing physical capacities give $a\le n$, so both return arcs are unsaturated. Complementary slackness implies $\pi_t-\pi_s\ge T+1$ and $a(\pi_t-\pi_s)=a(T+1)$. For physical arcs, simultaneous positive flow in both directions would force contradictory strict potential increases. Hence each undirected edge carries at most one unit of physical flow.

Clip $\pi-\pi_s$ to the integer interval $[0,T+1]$. These are valid temporal-cut labels. The edge-wise complementary-slackness identities, summed with flow conservation, bound their capacity by

$$a(T+1)-\sum_{u,v}f(u,v).$$

The cut premise therefore makes this flow profit at least $k$. The proved integral path-decomposition theorem yields $a$ simple source-to-target paths, with total length at most the physical flow volume and edge congestion at most one. Thus their lengths satisfy

$$k\le\sum_{i=1}^a (T+1-|P_i|).$$

Each path longer than $T$ contributes at most zero; each shorter path contributes at most $T$, since $s\ne t$ makes its length positive. There are therefore at least $\lceil k/T\rceil$ paths of length at most $T$. Selecting that many gives exactly `ReferenceReduction.SourcePaths`. Specializing $T=\tau$ proves `ShortSourcePaths.sourcePaths_at_tau`.

The required finite integral-flow, negative-cycle/potential, and decomposition proofs are included in `ResidualVendor` and checked under the same Lean version. They are adapted source proofs, not external axioms.

### 8.4 Terminal packing by finite prefix decomposition

For each non-source terminal in $W$, reverse its $r=\lceil k/\tau\rceil$ source paths. Each copy is indexed separately. Lift every path to an ordered list of a private start atom, its physical edge atoms, and a common root atom. Copies from the same terminal have disjoint physical edge sets. `TerminalProjectionInput` proves that each terminal has exactly $r$ indexed copies.

The abstract `PrefixSystem.System` consists of finite ranked supports with private first atoms. A state assigns every input a prefix and partitions inputs into live prefixes and finished components. Finished components are full single paths, stars at one atom, or cyclic components with specified join atoms. Their supports are pairwise disjoint. Live prefixes meet finished support only at boundary endpoints. Every live endpoint is either a finished boundary, a full endpoint, or the first shared atom of another live prefix.

Minimize the natural number

$$|\mathrm{live}|+\sum_i\operatorname{rank}_i(\mathrm{end}_i).$$

Every reduction preserves all stated invariants. An endpoint-marked prefix at a finished boundary extends that component. A full marked prefix finishes as a singleton. Two prefixes with the same first shared atom finish as a star, with all affected live prefixes truncated at that atom. A first shared atom lying inside another live prefix permits a strict truncation. These moves imply that, in a minimum with live prefixes, first shared atoms are distinct and internal, each is the endpoint of exactly one other live prefix, and these receiver assignments form a fixed-point-free permutation.

Each live prefix then has a second shared atom. If that atom lies on the receiver of its first one, shortening the receiver replaces the old endpoint witness by this second shared atom and decreases the measure. The remaining configuration is handled by a minimal finite receiver cycle. Either simultaneous second-point cuts strictly shorten prefixes while preserving all first-point witnesses, or the obstruction propagates around that cycle and forces its prefixes to have only their first shared atom and endpoint as shared atoms. In the latter case the cycle is isolated from all other prefixes and can be finished as a cyclic component. Both cases decrease the measure, contradicting minimality. `PrefixDecomposition.exists_decomposition` concludes that a finished state with no live inputs exists. The finite-cycle argument permits either parity.

Projection back to graph walks is explicit. Full paths and root stars yield root routes. A star at a physical edge orders its legs by their approach endpoint, using a cyclic permutation with at most two side changes; hence its common edge is crossed at most twice. For a cyclic component each edge atom occurs in at most two prefixes, and each prefix participates in at most two routes, giving congestion at most four. Private starts and same-terminal edge exclusivity prove route endpoints are distinct. Each route is the concatenation of two actual prefix walks and at most one bridging edge, so its length is at most $2\tau+1\le4\tau$.

Cycle erasure gives simple paths and can only remove edges. Finished support separation means a physical edge can occur in only one component. The assembly proves an exact bijection between component indices and input copies, preserving every terminal's multiplicity. There is one output path starting at each input copy, so each non-source terminal is incident to at least $r$ paths. This proves all six fields of `ReferenceReduction.TerminalPacking` in `TerminalPacking.terminalPacking_of_sourcePaths`.

### 8.5 Explicit uniform startup

The startup machine's initial input is its own ID, its numbered incident ports, and an optional source packet list. Its nine-field message carries the numeric ID, activation depth, parent-port flag, subtree count, subtree maximum depth, and the four shared parameters $n,R,k,\deg(s)$.

The source activates immediately. Every other node activates on its first received wave and chooses a local parent port. `ConcreteBFSWave` proves activation time equals graph distance and parent depth decreases by one. A node begins echoing only after all neighbors have announced their parent decisions and every child has echoed. The tree proofs establish that these echoes carry exact subtree counts and maximum depths; the root obtains $n$ and $R$. The source supplies $k$ and its degree, and the metadata spreads along the parent tree.

All nodes continue transmitting until the common metadata-certified clock $8R$. Metadata reaches every node earlier, and `run_eq_open` proves that the actually stopping machine agrees with the analyzed permanent transducer through this common deadline. At that time the machine has exactly the canonical shared parameters, its own BFS depth, the received neighbor IDs, and its original source-only input.

The nested-pair codec is bounded by $1024(1+e+b)\lceil\log_2 n\rceil$ bits under the fixed ID and packet-count exponents. The actual send/update code uses received numeric IDs; inversion to abstract ID labels occurs only in the output representation bridge. `ConcreteBFSCorrect.machine_correct` proves the complete startup specification, and `ConcreteBFS.reference` packages it without any external premise.

### 8.6 The final closed result

Let

$$
c=\max\{1024(1+e+b),118+e+b+p\},\qquad q=c\ell+1.
$$

All these constants are fixed before the input graph. The chosen accuracy parameter satisfies $\alpha\le a+1$. The proved startup gives BFS constant 8, so a valid round coefficient is

$$C=463856467968\cdot9\cdot(a+2).$$

The final theorem constructs all old reference fields, instantiates the actual uniform local program, and proves that every supported execution delivers the original packet values. Its completion time is a literal prefix length of the full wire transcript and satisfies

$$
T\le C(\operatorname{diam}(G)+k)(\ln n)^3,
\qquad
\Pr[T>Cq\,\mathrm{OPT}(\ln n)^3]\le n^{-\alpha}.
$$

The singleton branch completes in zero rounds. The maximum word width is $c\lceil\log_2 n\rceil$, which is also the alphabet used to define OPT. The public theorem takes no path, packing, startup, or coding theorem as an input.
