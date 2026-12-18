# Optimal Congest Broadcast: Lean 4 formalization

A machine-checked proof of Theorem 1.1 (restated as Theorem A.1) of the paper
*Universally Optimal CONGEST Broadcast*.

## What is proved

The main result is `Congest.ClosedTheorem.theorem_1_1` in
`Congest/ClosedTheorem.lean`. For every fixed failure exponent and fixed
polynomial bounds on identifiers, packet count, and packet word size, one
local algorithm, chosen before the graph, works on every connected finite
undirected simple graph with `n ≥ 2` nodes:

1. Each directed edge carries at most one message of `O(log n)` bits per round.
2. Every execution delivers all `k` packets to every node, for every payload.
3. Every execution completes within `C * (diameter + k) * (log n)^3` rounds.
4. Completion takes more than `C * comparison * OPT * (log n)^3` rounds with
   probability at most `n^(-α)`.

`OPT` (`Benchmark.OPT`) is the minimum worst-case time of any deterministic,
graph-specific protocol with the same message width; network coding is
allowed. The theorem includes the BFS startup from the original local
knowledge model (own ID, ports, packets at the source only).

The theorem has no hypotheses standing in for cited results. The prior-work
facts the paper relies on (temporal cuts, short edge-disjoint source paths,
terminal packing, the coding lower bound) are proved in this project. Lean
reports only its standard axioms:

```text
'Congest.ClosedTheorem.theorem_1_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom `axiom`, `unsafe` definition, or `native_decide`.

## Check it yourself

Requires [elan](https://github.com/leanprover/elan). The project pins
Lean 4.24.0 and mathlib v4.24.0.

```sh
lake exe cache get                      # download compiled mathlib
lake build                              # check every proof
lake env lean Audit.lean                # print axioms of the main results
python3 proof_tools/check_sources.py    # scan sources for sorry/axiom/unsafe
```

## Where to look

- `PROOF_GUIDE.md` maps the paper's arguments to the Lean modules.
- `VERIFICATION.md` and `verification/` record the build and axiom audit.
- `Congest/ResidualVendor/` holds min-cost-flow proofs adapted from
  [Cslib Frontier](https://www.cslib.io/cslib-frontier/) (Apache 2.0); see
  `PROVENANCE.md` there.
