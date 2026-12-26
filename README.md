# matchoid-fpt-lean

[![CI](https://github.com/taninamdar/matchoid-fpt-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/taninamdar/matchoid-fpt-lean/actions/workflows/ci.yml)

A Lean 4 / Mathlib formalization of a fixed-parameter approximation algorithm for submodular
maximization over matchoids: Theorem 1.1 of the manuscript "A (1-1/e-ε) FPT Approximation for
Submodular Maximization over Matroid Intersections, and Applications" (Tanmay Inamdar, 2026).

**Theorem 1.1.** Let `f` be a nonnegative submodular function on a ground set of size `n`, given
by a value oracle, and let `𝕄` be a `t`-matchoid given by independence oracles. For every
`k ≥ 1` and `0 < ε < 1`, the algorithm returns a feasible set of size `k` whose value is at
least `(1 - 1/e - ε)` times the value of every feasible set of size `k`, using
`n · 2^{O((tk²/ε) log(tk/ε))}` oracle queries.

## Repository map

- `Challenge.lean`: the statement surface. It contains every definition used by the two
  advertised theorems (the algorithm included), followed by the theorems with `sorry`.
- `Solution.lean`: the same two theorems, proved from the library.
- `MatchoidFPT/`: the proof development. `MatchoidFPT/Defs.lean` holds the same definitions as
  `Challenge.lean`; the other modules hold the lemmas.
- `STATUS.md`: map from the manuscript's lemmas to Lean names, and all known divergences.
- `comparator.json`: the declarations `lake comparator` checks.
- `formalization.yaml`: Palomar metadata (provenance, authorship, automation, fidelity).

| Statement | Lean | Proved in |
|---|---|---|
| Theorem 1.1, approximation | `MatchoidFPT.theorem_1_1` | `MatchoidFPT/ExactMain.lean` |
| Theorem 1.1, running time | `MatchoidFPT.theorem_1_1_time` | `MatchoidFPT/ExactCost.lean` |

The running time is stated in a cost model where each value query to `f` and each independence
query to a matroid costs one step and all other computation is free; the Lean statement gives an
explicit bound on the number of queries and shows that no linear program is solved.

## Provenance

All Lean code in this repository was written by Claude Opus 5.5 (Anthropic) working as a coding
agent, directed by Tanmay Inamdar. See `formalization.yaml` for details.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

`verify-comparator.sh` needs Linux, `bwrap` (bubblewrap) and Python 3. It replays the solution
through the Lean kernel and the toolchain's bundled kernels (nanoda and con-ron).

This repository is intended for submission to [Palomar](https://palomar-registry.org/) via
https://submit.palomar-registry.org/.

## License

Apache-2.0 (see `LICENSE`).
