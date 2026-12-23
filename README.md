# Green’s Problem 27 in three pages

Zecheng Li proved Green’s Problem 27. See his [paper](https://zenodo.org/records/25440649) and [formalization](https://github.com/lang1lang1/Green-Problem-27).

For every prime $p\ge3$, let $m(p)$ be the least size of a nonempty $A\subseteq\mathbb Z/p\mathbb Z$ in which every attained sum has at least two unordered representations, with repeated summands allowed. Then $m(p)\ge c(\ln p)^2$ for an absolute $c>0$. [Three-page proof](Green27.pdf) · [Lean theorem `Spot.Blueprint.problem27`](SpotProgram/ShortProof/ColorFinish.lean) · [Problem definitions](SpotProgram/Statement.lean)

The proof averages the gains from alternative pair representations, picks one length maximizing normalized sumset growth, and uses Pascal slices to extract a period. The Lean development uses Mathlib alone and contains no proof code from Li.

**AI assistance.** This work was produced with AI assistance and checked in Lean. It has not been peer reviewed. The Lean statements specify the results.

## Further results

### Explicit constant

A separate long-sumset argument using Hankel rank proves $m(p)\ge(\ln p)^2/1121192^2$ for every prime $p\ge3$. [`Spot.Blueprint.problem27_long_sums`](SpotProgram/Constant/ColorFinish.lean)

### RANK, RANK′ and RANKβ

The universal conjectures ask for an absolute $C$ such that every no-unique-sums set $A$ of size $n$ in an odd prime field has a subset $S$ of size at most $C\sqrt n$ with the specified property.

| Conjecture | Required property of $S$ | Lean disproof |
|---|---|---|
| RANK | Its pair-collision space over $\mathbb Q$ has rank $\lvert S\rvert-1$, with $\lvert S\rvert\ge2$. | [`Spot.Blueprint.not_rank`](SpotProgram/Torsion.lean) |
| RANK′ | $S$ admits no Freiman 2-isomorphism into $\mathbb Z$. | [`Spot.Blueprint.not_rank'`](SpotProgram/Counterexample.lean) |
| RANKβ | The rational span of the pair-collision vectors of $S$ contains an integral vector whose evaluation on $S$ is nonzero modulo $p$. | [`Spot.Blueprint.not_rankβ`](SpotProgram/Torsion.lean) |

For every positive integer $b$, the construction gives one odd prime $p$ and one such $A$ with $n>b$, both $\lvert A+A\rvert$ and $\lvert A-A\rvert$ greater than $bn^{3/2}$, and $\ln\lvert kA\rvert\le564\sqrt{k\lceil\sqrt n\rceil}$ for every integer $k\ge1$. Every $S\subseteq A$ of size at most $b\sqrt n$ admits a Freiman 2-isomorphism into $\mathbb Z$ that lifts its residues. In particular, it has none of the three properties in the table. Every non-rectifiable $S\subseteq A$ also satisfies $\lvert S\rvert\ge n/[4(140\lfloor\log_2 n\rfloor+2)^3]$. [`Spot.Chain.remaining`](SpotProgram/Remaining.lean) · [Lift and collision span](SpotProgram/Torsion.lean)

The near-minimal case $n=O((\log p)^2)$ remains open. In this construction $p\le n^{141}$.

### Coincidence laws and other sumset bounds

Let $P$ be the least prime divisor of the order of a nontrivial finite abelian group. For each fixed arity $h\ge2$ and quota $k\ge2$, the minimum size of a set in which every attained $h$-fold sum has at least $k$ unordered representations is $(\log P)^{d+o(1)}$ as $P\to\infty$. The integer $d$ is the least positive integer with $k(d!)^h h!\le(dh)!$. A finite estimate controls the minimum length of an ordered rectangle with no unique sum and bounded sumset growth. [Eight-page proof](Coincidence.pdf) · [Markdown](PROOF.md) · [`Green27.Coincidence.coincidence_bound`](Staircase/ManyLower.lean) · [`Green27.Coincidence.coincidence_law`](Staircase/ManyLaw.lean)

| Result | Lean entry points |
|---|---|
| The $(2,2)$ equivalence, finite-group quadratic lower bound, and original prime-field proof and coefficient. | [`uniform_two_iff`, `pair_endpoint`, `prime_lower`](SpotProgram/PrimeLower.lean) · [`problem27_by_paths`, `problem27_by_paths_explicit`](SpotProgram/ColorFinish.lean) |
| Exact pair staircase, including exponent $3$ for four representations and the upper bound for integer moduli. | [`staircase_limit`, `four_limit`](Staircase/TrailMain.lean) · [`ThreeReps.staircase`](ThreeReps/Staircase.lean) · [`group_staircase`, `Pattern.pair_order`](Staircase/GroupStaircase.lean) |
| For each fixed $h\ge3$, exponent $2$ at quota two. For triples, exponent $3$ at quota sixteen, with a distinct-input upper witness. | [`HFold.mh_lower`](HFold/Lower.lean) · [`HFold.mh_upper`](HFold/Bound.lean) · [`triple_degree`, `triple_sixteen`](Staircase/ManyLaw.lean) |
| Collision Walk, capped sums, popular differences and linear patterns, and distinct-input pair sums. | [Collision Walk](CollisionWalk/Collision.lean) · [Capped sums](HFold/CappedSums.lean) · [Popular differences](CollisionWalk/PopularDimension.lean) · [Distinct inputs](CollisionWalk/DistinctPairs.lean) · [Pair orders](CollisionWalk/Order.lean) · [Four representations](CollisionWalk/Four.lean) |
| Failure of the translated-self-sum dichotomy at size $O((\log p)^2)$, and a positive criterion for non-rectifiability when components lie in short progressions. | [`Spot.Inverse.no_dichotomy`, `unions`](SpotProgram/Inverse.lean) · [`rank'_of_progressions`](SpotProgram/Progressions.lean) |
| A fixed-label exit argument marks at most $36r$ letters to reach a quarter of the rows when each row has at least half its partners available. | [`Green27.score_exit_pins`](SpotProgram/Readiness.lean) |

Earlier staircase bounds are due to Łuczak and Schoen (2008). The ternary construction in `HFold.mh_upper` follows Li’s upper-bound construction.

### Pair-weight certificates

Every nonempty alternate replacement table on $n$ labels admits signed integer weights $w$ with $Rw=q(e_x-e_y)$ for distinct labels, $1\le q\le B^{\lceil\sqrt n\rceil}$, and polynomial encoding length for the fixed base $B$. The weighted identity holds in every abelian realization, and the development provides an executable checker for prime-field realizations. Existence follows from averaging and a maximizing length, before a prime-field realization is supplied. The development also proves an exact finite potential alternative and equivalences with relative growth and a restricted short-sumset estimate. [Certificate existence](SpotProgram/PairWeights/Certificate.lean) · [Checker](SpotProgram/PairWeights/PairBalance.lean) · [Finite alternative](SpotProgram/PairWeights/Alternative.lean) · [Growth equivalences](SpotProgram/PairWeights/GrowthDual.lean) · [Prime-field endpoint](SpotProgram/PairWeights/PrimeGrowth.lean) · [`problem27_by_certificate`](SpotProgram/PairWeights.lean)

### Nonabelian groups

For a finite group write $P$ for the least prime divisor of its order. For finite solvable groups with $P\ge7$, the minimum size of a set whose ordered square has no unique product is $\Theta(\log P)$. For pair quotas two and three, counting distinct multisets of letters, the minimum is $\Theta((\log P)^2)$ in nilpotent groups as $P$ grows. The factorial-threshold upper bound extends to all finite groups as $P$ grows. In odd-order nilpotent groups, a nonempty rectangle with no unique ordered product also satisfies $\lvert BA\rvert\ge c(\log P)^2$. The development includes witnesses with noncommuting inputs under the stated coset hypotheses, the swap-insensitive characterization of unique-product failure for torsion-free groups, and continuity of the minimum in the compact limit model. [Bounds](Nonabelian/Bounds.lean) · [Quotas](Nonabelian/Quota.lean) · [Mixed witnesses](Nonabelian/Mixed.lean) · [Unique products](Nonabelian/Swap.lean) · [Group rings](Nonabelian/Rings.lean) · [Limits](Nonabelian/Limit.lean)

## Verification

Build with `lake build` and run `lake env lean Audit.lean` with the pinned [Lean toolchain](lean-toolchain) and [Mathlib revision](lake-manifest.json). [Cloud build](build.log) · [Axiom audit](audit.log) · [Source checks](measure.log)

The [kernel replay script](check) checks the earlier pair proof. [Replay transcript](verify.log)

## License

Apache 2.0.
