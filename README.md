# Coincidences in finite sumsets

**PROVED** · One finite estimate gives the coincidence law for every fixed arity and quota, and the lower bound in Green's Problem 27 with its explicit coefficient. [Paper, eight pages](Green27.pdf) · [Markdown](PROOF.md) · [Finite theorem](Staircase/ManyLower.lean#L91)

Let P be the least prime divisor of the order of a nontrivial finite abelian group. Count unordered representations, including the input, and allow repeated summands. For h,k ≥ 2 the least positive d satisfying k(d!)^h h! ≤ (dh)! gives the exponent of the minimum size, uniformly as P grows. The theorem also controls the minimum length of an ordered rectangle with no unique sum and bounded sumset growth. For two summands this length is at most ⌈√|A|⌉. Taking h = k = 2 yields m(p) ≥ c(log p)² for every odd prime, with no loss in the exponent.

Zecheng Li proved Green's Problem 27. See his [paper](https://zenodo.org/records/25440649) and [formalization](https://github.com/lang1lang1/Green-Problem-27). This development uses Mathlib alone. The problem definitions in [Statement.lean](SpotProgram/Statement.lean) are unchanged.

**AI assistance.** This work was produced with AI assistance and checked in Lean. It has not been peer reviewed. The Lean statements specify the results.

## Theorems

| Lean declaration | Statement |
|---|---|
| [`Green27.Coincidence.coincidence_bound`](Staircase/ManyLower.lean#L91) | A finite estimate for the common rectangle length and a matching construction at the factorial threshold. |
| [`Green27.Coincidence.coincidence_law`](Staircase/ManyLaw.lean#L84) | Both bounds for the minimum and the small-arity and small-quota cases. |
| [`Green27.Coincidence.uniform_two_iff`](SpotProgram/PrimeLower.lean#L10) | The (2,2) multiset condition is equivalent to a different unordered pair for every input. |
| [`Green27.Coincidence.pair_endpoint`](SpotProgram/PrimeLower.lean#L37) | The exact quadratic lower bound in finite groups, obtained from the common estimate. |
| [`Green27.Color.prime_lower`](SpotProgram/PrimeLower.lean) | The prime-field lower bound stated directly without project definitions. |
| [`Spot.Blueprint.problem27_by_paths`](SpotProgram/ColorFinish.lean) | For every prime p ≥ 3, c(log p)² ≤ m(p). |

The [audit](Audit.lean) follows local proof dependencies of both results and checks that they use the same finite theorem. It also expands the Problem 27 statements without project notation and prints the axioms. [Build](build.log) · [Audit transcript](audit.log) · [Source checks](measure.log)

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
| `Green27.Walk.collisionWalk` | A local payment condition on rewrite rules forces a route beating averages. Several results above are re-derived through it. |
| `Green27.Walk.popular_difference_dimension` and relatives | Dimension bounds for sets with popular differences and for a+2b patterns. |
| `Green27.distinctInputs_order` | The minimum for sums with distinct inputs in groups of odd order is Θ((log P)²). |
| `Spot.Blueprint.problem27_by_paths_explicit` | An explicit constant c in m(p) ≥ c(log p)². It is valid but astronomically small. |
| [`Green27.Coincidence.coincidence_law`](Staircase/ManyLaw.lean), [`many_lower`](Staircase/ManyLower.lean) | For h,k ≥ 2, the minimum size with k unordered representations of every attained h-fold sum is (log P)^{d+o(1)}, where d is the least positive integer with k(d!)^h h! ≤ (dh)!. The law also covers h ≤ 1 and k ≤ 1. |
| [`Green27.Coincidence.triple_degree`, `triple_sixteen`](Staircase/ManyLaw.lean) | Sixteen unordered representations of each attained triple sum give exponent 3. The upper witness also has at least sixteen representations by distinct inputs. |
| [`Spot.Inverse.no_dichotomy`, `unions`](SpotProgram/Inverse.lean) | For every fixed positive q and all sufficiently large primes, some no-unique-sum set of size O((log p)²) has neither a contained union of at most q translated self-sums capturing a 1/q fraction, nor any union cover with total base size at most q⌊log₂ p⌋. The finite bound quantifies over all families simultaneously. |
| [`Spot.Blueprint.Joint.rank'_of_progressions`](SpotProgram/Progressions.lean) | A finite criterion for a small non-rectifiable subset of a no-unique-sum set when enough components lie in short arithmetic progressions. Each component may have its own step and gaps. |

We know of no prior result giving the exact exponents h(k) for k ≥ 4, but we have not completed a thorough literature check. Corrections are welcome. Earlier bounds for M_k are due to Łuczak and Schoen (2008). The ternary construction in `HFold.mh_upper` follows Li's upper-bound construction.

## Reading guide

| Paper | Lean entry points |
|---|---|
| §1. Construction | [Dyadic core](ThreeReps/StaircaseCore.lean) · [Partitions](Staircase/PartitionStaircase.lean) · [Simultaneous quotas](Staircase/Quota.lean) |
| §2. Rectangle length and the selector | [Width](Staircase/RectangleWidth.lean) · [Pascal slices](SpotProgram/Slices.lean) · [Selector exchange](Staircase/ManyTables.lean#L121) |
| §3. Colored trails and offsets | [One trail](SpotProgram/ColorPath.lean) · [Cover](Staircase/TrailCover.lean) · [Iteration](Staircase/SparseIteration.lean) |
| §4. Partition obstruction | [Products](Staircase/ManyPower.lean) · [Scores](Staircase/ManyPeak.lean) · [Cancellation](Staircase/TrailMatches.lean) · [Counting](Staircase/ManyFinish.lean) |
| §5. Pair scale | [Exits](SpotProgram/Exit.lean) · [Batching](SpotProgram/ColorBatch.lean) · [Pair width](Staircase/RectangleWidth.lean#L159) |
| §§6 and 7. Directions and edges | [Stable cover](SpotProgram/NetCover.lean) · [Layout](SpotProgram/BuildLayout.lean) · [Selection](SpotProgram/ColorSelect.lean) · [Supply](SpotProgram/ColorScale.lean) |
| §§8 and 9. Packing and induction | [Contraction](SpotProgram/RadiusStep.lean) · [Packing](SpotProgram/RadiusDescend.lean) · [Compression](SpotProgram/Compression.lean) · [Growth](SpotProgram/ColorProfile.lean) |

The pair argument in Lean permits some exceptions to the exit hypothesis. See [FewClosed](SpotProgram/Exit.lean). The paper uses only the case with no exceptions.

## Lean source size

Counts include comments and blank lines and exclude Mathlib. The two entry-point counts include their repository-local imports. The project total includes the audit and the original public helper proofs retained for downstream users.

| Scope | Previous lines | Current lines |
|---|---:|---:|
| Problem 27 entry point (`SpotProgram.ColorFinish`) | 5,716 | 15,958 |
| Coincidence law entry point (`Staircase.ManyLaw`) | 11,480 | 15,957 |
| Shared by both entry points | 840 | 15,824 |
| Union of both entry points | 16,356 | 16,091 |
| `SpotProgram/` | 9,699 | 9,502 |
| All Lean files | 23,360 | 23,911 |

The proof compressions save 102 lines in six `SpotProgram/` files. The unification moves the explicit rectangle estimate into `Staircase/`.

## Verification

The five default libraries use the compiler in [lean-toolchain](lean-toolchain) and the Mathlib revision in [lake-manifest.json](lake-manifest.json). Run `lake build` and `lake env lean Audit.lean` to reproduce the build and axiom audit. The separate [kernel replay script](check) requires lean4export and nanoda. The [replay transcript](verify.log) records an earlier version of the lower-bound proof.

## License

Apache 2.0.
