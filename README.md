# CONGEST broadcast: Lean 4 formalization

This project formalizes the main theorem of the supplied paper,
*Optimal Congest Broadcast*. It constructs local network
programs and proves their payload correctness, communication bounds, and
probabilistic completion-time bounds. The final theorem proves every
previously assumed related-work fact and the actual BFS startup machine.
Its logical dependencies are Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`; no related-work theorem remains a hypothesis.

## Reproduce the check

The project pins **Lean 4.24.0** and **mathlib v4.24.0**, with mathlib commit
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7` recorded in `lake-manifest.json`.
With Lean's `elan` toolchain manager installed, run these commands in the
extracted project directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 proof_tools/check_sources.py
```

The first command downloads mathlib's compiled cache; it does not replace
the checking of this project's proof terms. `lake build` checks the project
against the pinned compiler and dependency versions. The archive contains
the sources and reproducibility information, not a copy of the Lean compiler
or the multi-gigabyte mathlib cache. An internet connection is needed to
obtain those dependencies on a new machine.

## Public entry points

- `Congest.ClosedTheorem.theorem_1_1`, in `Congest/ClosedTheorem.lean`,
  is the main result. It chooses one uniform program before the graph and
  includes startup from the original local knowledge model, the singleton
  branch, delivery correctness, and both completion-time bounds.
- `Congest.Main.theorem_1_1`, in `Congest/Main.lean`, is the uniform
  post-startup theorem. `Congest.Main.proved_protocol` supplies its guarantees
  for an individual instance.
- `Congest.UniformTheorem.Guarantees` exposes the full conclusions.
  `Congest.ClosedTheorem.provedPriorFacts` constructs every field of the
  old modular graph interface; `Congest.ConcreteBFS.reference` constructs
  the startup interface. Neither interface is a premise of the final theorem.
- `PROOF_GUIDE.md` maps the paper's arguments to the checked intermediate
  results. `VERIFICATION.md` records the final build and axiom audit.

## The proved claim

For every fixed failure exponent and fixed polynomial bounds on identifiers,
packet count, and packet word size, the same local algorithm family works on
every connected finite undirected simple graph. For `n ≥ 2`, writing `R` for
the maximum distance from the source, the conclusion has four parts:

1. Each directed edge carries at most one encoded message per round. The
   post-startup message width is at most
   `(118 + idExponent + packetExponent + payloadExponent) * Nat.clog 2 n`.
   As usual, silence is also allowed.
2. Every supported execution completes correctly, for every initial payload
   vector. The proof identifies a literal prefix of the actual network
   transcript in which every node holds all original packet values.
3. Every execution's completion time is at most
   `C * (diameter + k) * (Real.log n)^3`.
4. The probability that completion takes more than
   `C * comparison * OPT * (Real.log n)^3` rounds is at most `n^(-α)`.

An explicit admissible constant is

```text
C = 463856467968 * 9 * (a + 2),
α ≤ a + 1.
```

The proof chooses the integer `a` before the graph and payloads. These
constants are deliberately loose; the objective is a checked asymptotic
theorem, not a practical numerical tuning of the protocol.

The singleton case is immediate: the unique node is the source and already
holds every packet, so completion takes zero rounds. The startup interface
detects this case from an empty incident-port set.

Packet word sizes are explicitly bounded above and below by constant
multiples of `clog₂ n`, as required by the paper's `Θ(log n)` packet model.
The link alphabet used by `Benchmark.OPT` is fixed explicitly. This prevents
the benchmark from silently taking an infimum over arbitrary constants
hidden in the phrase `O(log n)`.

Including startup, the fixed coefficient of `clog₂ n` is

```text
max (1024 * (1 + idExponent + packetExponent))
    (118 + idExponent + packetExponent + payloadExponent).
```

The main theorem bounds every word in the complete startup/continuation
transcript by this width and uses this same width in `Benchmark.OPT`.
Writing this coefficient as `c`, the proved comparison constant is the
fixed integer `c * lowerFactor + 1`. Startup takes exactly `8 * R` rounds
on the non-singleton branch.

## Every former reference premise is proved

| Former premise | Checked construction |
|---|---|
| Positive, attained temporal-cut horizon | `TemporalCuts.tau_good`, `TemporalCuts.tau_pos` |
| Short, edge-disjoint source paths | `ShortSourcePaths.sourcePaths_at_tau` |
| Short terminal packing with congestion four | `TerminalPacking.terminalPacking_of_sourcePaths` |
| Lower bound against arbitrary deterministic coding | `CodingCut.information_bound`, `CodingCut.tau_le_fixed_width` |
| Existence of an admissible deterministic broadcast | `ConcreteBenchmark.deterministic_exists`, using `NodeFallback.admissible` |
| Uniform startup from own ID, ports, and source-only packets | `ConcreteBFS.reference`, proved from its explicit local machine |

The path theorem is proved using finite integral circulation, potentials,
and path decomposition. The terminal packing is proved by a finite
minimum-prefix argument, followed by actual graph-walk construction and
cycle erasure. The coding lower bound is proved by injectivity of actual
cross-cut message records, including silence. No citation is used as an
axiom or as a caller-supplied theorem.

The old `PriorFacts` and `UniformBFSReference` types remain useful internal
interfaces. The final theorem constructs their inhabitants and does not
quantify over them as assumptions. This statement-level check matters:
`#print axioms` alone would not reveal unproved theorem parameters.

The finite-flow infrastructure under `Congest/ResidualVendor` adapts proved
Lean code from [Cslib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/MaxFlow/MinCostFlow.html),
pinned at commit `7c25159ebb6c524deab1ccb0128ec99b9b4c1baf` and ported to
Lean 4.24.0. Its complete required source is included and checked with the
project. Original authorship, the Apache 2.0 license, and port provenance
are retained in that directory.

## The model and benchmark

`NetworkProgram.Program` has local computation, one-round exchange, local
random sampling, and sequential composition. Each data-producing primitive
can read only its local view, memory, and received messages. The graph is an
argument of the interpreter. It is not an argument of the algorithm's local
update functions.

The post-BFS program is `NodeProtocol.program`. Its arguments are learned
integers and the supplied numeric ID representation. `Bootstrap` proves
that local continuation selection and initialization recover that exact
program and its analyzed state after the proved explicit startup machine.

`Benchmark.Admissible` permits arbitrary local memory, graph-specific
deterministic code, and arbitrary encoded messages. It requires correctness
for **all** payload vectors while initializing only the source with the
payload. Thus the benchmark permits network coding and does not give the
competitor advance knowledge of the values it must deliver. `Benchmark.OPT`
is the actual minimum admissible worst-case horizon.

Randomness uses exact finite probability laws. "Every execution" for a
randomized correctness claim means every outcome of positive probability
under the specified conditional draws. Cost bounds hold pointwise even for
formal zero-weight choices. Local coin restriction results show that the
analysis's complete coin arrays can be sampled using only locally resident
tokens; nodes need no global enumeration of present IDs.

## Implementation choices made explicit

The main theorem is existential. The checked construction makes a few
constant-factor choices explicit while retaining its claimed asymptotics:

- Optimization uses rational grids and proved rational logarithm/exponential
  approximations; exact real-number messages are never sent.
- `L = Nat.clog 2 n`, the congestion cap is `64*(L+1)`, and the hierarchy
  uses `32*(a+2)*L` construction phases.
- The acceptance check rejects sampling overflow and excessive distinct
  edge users before reverse control messages. The equivalence to the good
  ideal sampled executions needed for progress is proved.
- A proved one-bit flooding program performs each global OR in `2*R`
  rounds. The implementation does not receive an unproved global OR oracle.
- The fallback uses a proved depth-based pipelined flood taking `R+k`
  rounds. It is a constant-additive variant of the paper's BFS pipeline.
- Fixed padding synchronizes stages and attempts. The elapsed-round counter
  is proved equal to the length of an actual completion prefix, including
  the synchronized startup cost.

`PROOF_GUIDE.md` gives the mathematical chain and the corresponding Lean
modules. `Audit.lean` prints the dependencies of the final results and
critical intermediate theorems. The source audit additionally rejects
`sorry`, `admit`, custom `axiom` declarations, unsafe definitions, native
evaluation tactics, external implementations, and kernel-checking bypasses.

## Source paper

The input was the 30-page attachment `optimal_congest_broadcast (2)(3).pdf`.
Its SHA-256 digest is:

```text
064003cc51deb559aba5b96a5f99349f5e3f32677a2f490f21b4d1d9c16d9cd8
```

The principal target is Theorem 1.1 on page 2, restated as Theorem A.1;
the full paper proof appears at the end of Appendix A. The supplied PDF is
not duplicated in this source archive.
