# Green's Problem 27: a short, self-contained proof of the lower bound

**Zecheng Li proved Green's Problem 27**: the smallest set A in Z/pZ in which every sum a+b has a second representation has size of order (log p)². See his paper ([Zenodo 25440649](https://zenodo.org/records/25440649)) and his [Lean formalization](https://github.com/lang1lang1/Green-Problem-27).

This repository gives a **different, self-contained proof of the lower bound m(p) ≥ c(log p)²**, machine-checked in Lean 4:

- **Short.** The paper is 6 pages ([PDF](Green27.pdf), [Markdown](PROOF.md)).
- **Independent of Li's code.** The Lean development depends only on Mathlib and uses no theorem or file from Li's project. The only things shared are the statement definitions (`NoUniqueSums`, `minimum`, `m`), which are character-for-character the same as Li's, so the theorem is literally the same claim.
- **Different method.**
  - Pascal slices replace the shortest-word reduction.
  - A difference graph and packing estimates replace frequency grouping.
  - The core counts sums by the endpoints of trails with distinct colors, by induction on sum length.

The project also proves several related results; see [Further results](#further-results-all-lean-verified-same-mathlib-only-project).

**AI assistance.** This work was produced with AI assistance (OpenAI Codex with GPT-6.3 Astra, and Anthropic Claude) and checked in Lean. It has not been peer reviewed. The Lean statements are the reliable part; please read them before relying on the paper. We make no claim of priority beyond what is stated here.

## Theorems

| Lean declaration | Statement |
|---|---|
| [`Green27.Color.prime_lower`](SpotProgram/PrimeLower.lean) | For every prime p and nonempty A ⊆ Z/pZ with no unique pair sum, \|A\| ≥ c(log p)², with one absolute c > 0. The statement uses no project definitions. |
| [`Spot.Blueprint.problem27_by_paths`](SpotProgram/ColorFinish.lean) | ∃ c > 0, ∀ prime p ≥ 3, c(log p)² ≤ m(p), with m as defined in [Statement.lean](SpotProgram/Statement.lean). |

The original and ported theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The audit transcript lists the checked declarations. An independent kernel replay accepted the initial lower-bound proof before the port. [Axiom audit](audit.log) · [Initial kernel replay](verify.log)

| Additional result | Entry point |
|---|---|
| Staircase upper bound over integer moduli | [ThreeReps.staircase](ThreeReps/Staircase.lean) |
| Exact prime staircase and four-representation exponent | [Green27.M4.Trail.staircase_limit and four_limit](Staircase/TrailMain.lean) |
| Finite-group staircase and coincidence patterns | [Green27.Coincidence.group_staircase and Pattern.pair_order](Staircase/GroupStaircase.lean) |
| Unordered h-fold upper and lower estimates | [HFold.mh_upper](HFold/Bound.lean) · [HFold.mh_lower](HFold/Lower.lean) |
| Collision Walk and bounded-multiplicity and popular-difference applications | [Collision Walk](CollisionWalk/Collision.lean) · [Capped sums](HFold/CappedSums.lean) · [Popular differences](CollisionWalk/PopularDimension.lean) |
| Distinct-input and pair-representation orders | [Distinct inputs](CollisionWalk/DistinctPairs.lean) · [Problem 27 order](CollisionWalk/Order.lean) · [Four representations](CollisionWalk/Four.lean) |
| Original explicit Problem 27 coefficient | [Spot.Blueprint.problem27_by_paths_explicit](SpotProgram/ColorFinish.lean) |

## Further results (all Lean-verified, same Mathlib-only project)

Write M_k(p) for the least size of a nonempty A ⊆ Z/pZ in which every attained sum a+b has at least k unordered representations, and h(k) = min{h : C(2h,h) ≥ 2k}. In a finite abelian group G, P is the least prime factor of |G|.

| Lean declaration | Statement |
|---|---|
| `Green27.M4.Trail.staircase_limit` | For every fixed k ≥ 2, log M_k(p) / log log p → h(k) as p → ∞ through primes. That is, M_k(p) = (log p)^{h(k)+o(1)}. |
| `Green27.M4.Trail.four_limit` | M_4(p) = (log p)^{3+o(1)}. |
| `ThreeReps.staircase` | M_k(p) ≤ K(log p)^{h(k)} for all k ≥ 2 and all p ≥ 2k−1, with one absolute K. |
| `Green27.Coincidence.group_staircase` | The same exponent law in every finite abelian group, with P in place of p. |
| `HFold.mh_lower`, `HFold.mh_upper` | For h-fold sums (every h-multiset has a different one with the same sum), the minimum size is (log p)^{2+o(1)} for each fixed h ≥ 3. |
| `Green27.Walk.collisionWalk` | The Collision Walk theorem: a local "payment" condition on rewrite rules forces a route beating averages. Several results above are re-derived through it. |
| `Green27.Walk.popular_difference_dimension` and relatives | Dimension bounds for sets with popular differences and for a+2b patterns. |
| `Green27.distinctInputs_order` | Sums with distinct inputs in groups of odd order: the minimum is Θ((log P)²). |
| `Spot.Blueprint.problem27_by_paths_explicit` | An explicit constant c in m(p) ≥ c(log p)². It is valid but astronomically small. |
| [`Green27.Coincidence.coincidence_law`, `many_lower`](Staircase/ManyLaw.lean) | For h,k ≥ 2, the minimum size with k unordered representations of every attained h-fold sum is (log P)^{d+o(1)}, where d is the least positive integer with k(d!)^h h! ≤ (dh)!. The law also covers h ≤ 1 and k ≤ 1. |
| [`Green27.Coincidence.triple_degree`, `triple_sixteen`](Staircase/ManyLaw.lean) | Sixteen unordered representations of each attained triple sum give exponent 3. The upper witness also has at least sixteen representations by distinct inputs. |
| [`Spot.Inverse.no_dichotomy`, `unions`](SpotProgram/Inverse.lean) | For every fixed positive q and all sufficiently large primes, some no-unique-sum set of size O((log p)²) has neither a contained union of at most q translated self-sums capturing a 1/q fraction, nor any union cover with total base size at most q⌊log₂ p⌋. The finite bound quantifies over all families simultaneously. |
| [`Spot.Blueprint.Joint.rank'_of_progressions`](SpotProgram/Progressions.lean) | A finite criterion for a small non-rectifiable subset of a no-unique-sum set when enough components lie in short arithmetic progressions. Each component may have its own step and gaps. |

We know of no prior result giving the exact exponents h(k) for k ≥ 4, but we have not completed a thorough literature check. Corrections are welcome. Earlier bounds for M_k are due to Łuczak and Schoen (2008). The ternary construction in `HFold.mh_upper` follows Li's upper-bound construction.

## Reading guide

Section numbers refer to the paper ([PDF](Green27.pdf), [Markdown](PROOF.md)).

| Paper | Lean entry points |
|---|---|
| §1. Split a sum in a rectangle | [Slices](SpotProgram/Slices.lean), [SumCounts](SpotProgram/SumCounts.lean), [PrimeLower](SpotProgram/PrimeLower.lean) |
| §2. Count by trail endpoints | [ColorPath](SpotProgram/ColorPath.lean), [ColorLists](SpotProgram/ColorLists.lean), [ColorBatch](SpotProgram/ColorBatch.lean) |
| §3. Control all displacements | [NetCover](SpotProgram/NetCover.lean), [NetThin](SpotProgram/NetThin.lean), [NetTable](SpotProgram/NetTable.lean) |
| §4. Choose centers and trim the partner sets | [ShiftNet](SpotProgram/ShiftNet.lean), [ScoreNet](SpotProgram/ScoreNet.lean), [CappedSum](SpotProgram/CappedSum.lean), [Residual](SpotProgram/Residual.lean), [BuildLayout](SpotProgram/BuildLayout.lean) |
| §5. Supply the edges | [ColorSelect](SpotProgram/ColorSelect.lean), [ColorSplit](SpotProgram/ColorSplit.lean), [ColorScale](SpotProgram/ColorScale.lean) |
| §6. Bound the packing numbers | [RadiusPair](SpotProgram/RadiusPair.lean), [Readiness](SpotProgram/Readiness.lean), [Clusters](SpotProgram/Clusters.lean), [RadiusStep](SpotProgram/RadiusStep.lean), [RadiusDescend](SpotProgram/RadiusDescend.lean), [Compression](SpotProgram/Compression.lean) |
| §7. Add the costs and induct | [ColorStage](SpotProgram/ColorStage.lean), [ColorProfile](SpotProgram/ColorProfile.lean) |

**Generality.** The paper assumes every small rectangle has an exit. The Lean argument proves the growth bound in any abelian group and allows a small number of exceptions per row. See [FewClosed](SpotProgram/Exit.lean) and [few_profile](SpotProgram/ColorProfile.lean). The formalization packages the row witnesses at the point of preparation. The definitions `shifts` and `near` do not inspect those witnesses, and `residual_count` works for an arbitrary family of sets.

## Build

```sh
lake exe cache get   # Mathlib cache
lake build
lake env lean Audit.lean   # prints the statements and their axioms
```

The additional library entry points are `ThreeReps`, `Staircase`, `HFold`, and `CollisionWalk`. The default build includes all five libraries. Run `lake env lean Audit.lean` for the declarations and their axioms.

The project uses Lean 4.35.0 ([lean-toolchain](lean-toolchain)) and the pinned Mathlib in [lake-manifest.json](lake-manifest.json). [check](check) reruns the independent kernel replay; it needs `lean4export` and `nanoda`.

## License

Apache 2.0.
