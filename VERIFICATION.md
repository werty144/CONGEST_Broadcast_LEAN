# Verification record

**The complete project builds, and the final theorem passes the axiom audit.**

Verified on **16 December 2026**. The main entry point is
`Congest.UniformTheorem.theorem_1_1` in `Congest/UniformTheorem.lean`.
Its post-startup counterpart is `Congest.Main.theorem_1_1`.

## Checked environment

| Component | Pinned version |
|---|---|
| Lean | 4.24.0 |
| Lean commit | `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` |
| mathlib | v4.24.0 |
| mathlib commit | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |

The checked mathlib working tree has no modified tracked files. The archive
contains 130 project modules, plus the aggregate import and audit files:
**132 Lean source files, totaling 29,882 lines**.

## Completed checks

| Command | Result | Retained output |
|---|---|---|
| `lake build` | Exit 0; all 7,482 dependency jobs complete | `verification/build.log` |
| `lake env lean Audit.lean` | Exit 0; 23 declarations audited | `verification/axioms.log` |
| `python3 proof_tools/check_sources.py` | Exit 0; source audit passes | `verification/source_audit.log` |

The build has ordinary style/linter warnings, including unused section
variables. It has no compilation errors. The aggregate `Congest.lean`
imports every project module, including the full uniform theorem.

For the main result, Lean reports exactly:

```text
'Congest.UniformTheorem.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

Every other audited declaration has the same three standard logical
dependencies. There is no `sorryAx`. The complementary source audit rejects
proof placeholders (`sorry`, `admit`), custom `axiom` declarations,
`unsafe` definitions, `native_decide`, external implementations, and
kernel-checking bypasses outside comments and strings. Source scanning is
supplementary; successful Lean checking is the substantive verification.

## Explicit assumptions from related work

The clean axiom report does **not** eliminate theorem hypotheses. The main
result is conditional on the following two visible interfaces, as permitted
by the task:

- `MainAnalysis.PriorFacts`: a positive cut parameter, the source short-path
  fact, the terminal-path packing stated in the cited proof, deterministic
  broadcast existence, and the cut lower bound for the fixed packet and
  link alphabets. The source-path and terminal-packing contracts are
  attributed to paper reference [12]; Appendix B identifies the packing as
  appearing in the proof of its Theorem 2.
- `Bootstrap.UniformBFSReference`: the standard uniform BFS/metadata
  primitive from paper reference [32], with a machine and constants chosen
  before graphs and inputs. Its original local input is own identifier,
  incident ports, and source-only payload input.

These interfaces contain no assumed optimizer, phase contraction,
congestion, record-installation, payload-delivery, or optimal-runtime
statement about the new algorithm. Those are proved in this development.
The facts from the cited literature themselves have not been formalized
here; they remain explicit assumptions rather than custom logical axioms.

## Scope of the checked result

The final theorem chooses a uniform program before the finite graph,
source, packet count, and values. For non-singleton connected graphs it
proves a common bound on all words in the actual startup/continuation
transcript, correct delivery on every positive-weight execution, the
worst-case completion-time bound, and the high-probability comparison with
`Benchmark.OPT`. Completion is witnessed by an actual transcript prefix
whose boundary memory contains every original packet value. The singleton
branch returns the local packets immediately.

The model has synchronous local rounds, finite encoded messages, exact
finite private randomness, and free local computation and memory. The
identifier and packet-count exponents, packet-width bounds, link-width
coefficient, and failure exponent are fixed before the instance. The
benchmark permits graph-specific deterministic code and coding, while
requiring correctness for every payload vector with source-only input.

The construction makes documented constant-factor changes to the paper's
pseudocode, including rational evaluation, stricter overflow rejection,
one-bit flooding for global checks, explicit padding, and a pipeline
fallback. The claimed asymptotic bounds are preserved. See `README.md`
and `PROOF_GUIDE.md` for the mathematical chain and exact conventions.

## Reproduction and integrity

After extracting `congest_broadcast_lean.zip`, run from its project folder:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 proof_tools/check_sources.py
sha256sum -c SOURCE_MANIFEST.sha256
```

Lean's `elan` manager must be installed. The first run needs network access
to obtain the pinned toolchain/dependencies. The archive excludes the
compiler, dependency cache, temporary experiments, and input PDF.
`BUILD_INFO.json` records machine-readable versions, results, and the source
paper hash. `SOURCE_MANIFEST.sha256` covers every delivered project file
except the manifest itself.
