# Provenance

Adapted from cslib-community/cslib-frontier, commit
`7c25159ebb6c524deab1ccb0128ec99b9b4c1baf`, Apache License 2.0.

Original source paths are the corresponding modules under
`CslibFrontier/Algorithms/Lean/MaxFlow`,
`CslibFrontier/Algorithms/ShortestPaths/Potential.lean`, and
`CslibFrontier/Foundations/Data/List/ConsecutivePairs.lean`.

The port removes Lean 4.37 module visibility syntax, targets Lean 4.24.0,
imports Mathlib tactics directly instead of Cslib.Init, and retains only
the dependency closure for finite integral min-cost circulation and path
decomposition. Original copyright and authorship headers are retained.
Any compatibility changes are local proof changes, not additional axioms.
