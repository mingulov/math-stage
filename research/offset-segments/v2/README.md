# Executable checks for the working revision

[Manuscript](../paper-v2/OMSS-v2-draft.pdf) · [Lean project](../formal/) · [Original range index](../range/) · [Contest baseline](../contest/)

From the offset-segments directory run `python3 v2/check.py` with Python 3.10+ and g++ supporting C++17. Use `controls`, `weighted` or `contest` as the final argument to run a single group. Temporary binaries are kept outside the checkout. The tests require assertions. No network access or judge input is needed.

| Part | Implementation and independent checks | Scope |
| --- | --- | --- |
| Fixed input, varying price | `omss.py` and `omss_check.py` in controls | Enumerate all intervals and compare exact line intersections, ties and cut certificates |
| Window decomposition | `guard_tree.py`, `slab_peel.py`, `linear_peel.py` | Check split choices, bridges and nested summaries |
| Sections 6–8 | `linear_range.py`, `range_hulls.py`, `local_range.py` | Build and test the chronological and physical indexes against independent scans |
| Tied winners | `tie_payload.py`, `linear_ties.py`, `linear_select.py`, `weighted_ties.py` | Check equality, counting, selection and weighted cases |
| Alternative queries | `offset_cover.py`, `radix_range.py`, `peel_pools.py` | Finite checks and a separate exploratory counting script |
| Weighted and run-length inputs | [C++ headers and six drivers](weighted/) and [prefix correction proof and exact oracle](weighted/EPOCHS.md) | Test positive weighted queries, laminar lookup, epochs, jumps, combined indexing and a run-length hybrid |
| Fixed-block contest solvers | [Four C++ variants](contest/) | Compare with the existing judge-format harness, literal oracle and editorial implementation |

The Python checks deliberately include scans, assertions, exact fractions and operation counters. The C++ checks use bounded inputs and retain diagnostic state. Neither constitutes an end-to-end implementation of the new RAM bounds. The original C++ index remains the baseline for arbitrary windows. Keep zero and negative optima, the shortest-length rule and the earliest-start rule in any replacement.

## Proof status

The eight early modules from [formal-research PR 1](https://github.com/mingulov/formal-research/pull/1) are already represented in the existing project. Keep the later table padding and cost lemmas in OffsetIndex. Reuse the [local winner predicate](../formal/FormalResearch/Discrete/OffsetStructure.lean) and [score split](../formal/FormalResearch/Discrete/OffsetComponents.lean).

The [new Lean module](../formal/FormalResearch/Discrete/OffsetPeel.lean) targets two facts in Section 6. Every proper split of a canonical winner has positive parts. A nonpositive optimum must be a singleton. Check its current CI status before relying on it. It does not cover the candidate tree, the time bound, or local queries. The [baseline inspection script](../formal/scripts/OffsetBaseline.lean) prints the prior theorem dependencies. The original contracts and primitive assumptions still apply.

Run the [pinned verification procedure](../formal/README.md) in formal/, including the import check, lake build, named audit, project-wide axiom check and fresh replay. Also run `lake env lean scripts/OffsetBaseline.lean`. The paper and the existing archive generator are separate. The v1 allowlist does not package this revision.
