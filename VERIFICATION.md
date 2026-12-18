# Verification record

**The full theorem is proved without related-work hypotheses.** The complete
project builds under the pinned Lean compiler. The public entry point is
`Congest.ClosedTheorem.theorem_1_1` in `Congest/ClosedTheorem.lean`.

Verified on **17 December 2026** (Europe/Zurich).

## Checked environment

| Component | Pinned version |
|---|---|
| Lean | 4.24.0 |
| Lean commit | `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` |
| mathlib | v4.24.0 |
| mathlib commit | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Included finite-flow source | Cslib Frontier commit `7c25159ebb6c524deab1ccb0128ec99b9b4c1baf`, ported and checked under Lean 4.24.0 |

The checked mathlib working tree has no modified tracked files. The archive
contains **184 project modules**, plus the aggregate import and audit files:
**186 Lean source files, totaling 37,988 lines**.

## Completed checks

| Command | Result | Retained output |
|---|---|---|
| `lake build` | Exit 0; 7,536 dependency jobs complete | `verification/build.log` |
| `lake env lean Audit.lean` | Exit 0; 36 declarations audited | `verification/axioms.log` |
| `python3 proof_tools/check_sources.py` | Exit 0; recursive source audit passes | `verification/source_audit.log` |

The build has ordinary style/linter warnings, including unused section
variables. It has no compilation errors. `Congest.lean` imports every project
module, including the complete final theorem and all included flow proofs.

For the main result, Lean reports:

```text
'Congest.ClosedTheorem.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

All 36 audited declarations have only these standard foundational
dependencies. There is no `sorryAx`. The complementary source audit rejects
proof placeholders, custom `axiom` declarations, `unsafe` definitions,
`native_decide`, external implementations, and kernel-checking bypasses
outside comments and strings. It scans subdirectories recursively, including
the vendored minimum-cost-flow proofs. Source scanning is supplementary;
successful Lean checking is the substantive proof verification.

## The statement is also checked

A clean axiom report does not by itself remove theorem hypotheses.
Accordingly, `Audit.lean` prints the public theorem's complete type, and
the final statement was reviewed separately from its dependency report.

The final theorem does **not** take either of the old reference interfaces
as a premise:

- `ClosedTheorem.provedPriorFacts` constructs every field of
  `MainAnalysis.PriorFacts` using the proved temporal cut, source-path,
  terminal-packing, deterministic-existence, and coding-bound results.
- `ConcreteBFS.reference` constructs `Bootstrap.UniformBFSReference`
  from an explicit local machine, its operational correctness proof,
  its common stopping-time proof, and its message-size proof.

The same `TemporalCuts.tau G source k` is used for source paths, terminal
packing, and the coding lower bound. The program existential precedes
every graph, source, packet count, identifier assignment, and payload.
The actual wire bound and `Benchmark.OPT` use exactly the same fixed
link-width coefficient.

The remaining premises describe the intended input model: a finite
connected simple graph, positive packet count, polynomial identifier and
packet-count bounds, and upper/lower logarithmic packet widths. The
non-singleton and singleton cases are both present in the theorem.

## Scope of the checked result

For non-singleton connected graphs the theorem proves bounded words in the
actual startup/continuation transcript, correct delivery on every supported
execution, the worst-case completion-time bound, and the high-probability
comparison with `Benchmark.OPT`. Completion is a literal prefix of the
full wire transcript whose actual boundary memory contains all original
packet values. The singleton branch returns the local packets immediately.

The model has synchronous local rounds, finite encoded messages, exact
finite private randomness, and free local computation and memory. The
benchmark allows graph-specific deterministic code, arbitrary local memory,
and arbitrary encoded messages, including network coding. It requires
correctness for every payload vector while exposing the input vector only
at the source. Silence is counted explicitly in the information bound.

For fixed identifier exponent `e`, packet-count exponent `b`, packet-width
upper factor `p`, and lower factor `l`, the proved constants are

```text
c = max (1024 * (1 + e + b)) (118 + e + b + p)
q = c * l + 1
startup rounds = 8 * R
C = 463856467968 * 9 * (a + 2), where alpha <= a + 1
```

The actual word width is at most `c * Nat.clog 2 n`, and the bounds are

```text
T <= C * (diameter + k) * (Real.log n)^3
Pr[T > C * q * OPT * (Real.log n)^3] <= n^(-alpha).
```

These explicit constants are generous. The formalization retains the
paper's stated asymptotic guarantees. `PROOF_GUIDE.md` explains the entire
mathematical chain, including the proofs replacing all related-work inputs.

## Reproduction and integrity

After extracting `congest_broadcast_from_axioms.zip`, run these commands
from its `congest_broadcast_lean` directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 proof_tools/check_sources.py
sha256sum -c SOURCE_MANIFEST.sha256
```

Lean's `elan` manager must be installed. A new environment needs network
access to obtain the pinned compiler and dependencies. The archive excludes
the compiler, dependency cache, temporary experiments, and the input PDF.
All project proofs, required vendored flow proofs, attribution and license,
dependency pins, final logs, and proof documentation are included.

`BUILD_INFO.json` records the versions, check results, axiom reports, and
source-paper identity. `SOURCE_MANIFEST.sha256` covers every delivered
project file except the manifest itself.
