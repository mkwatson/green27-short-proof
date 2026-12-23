# Green's Problem 27: a short, self-contained proof of the lower bound

**Zecheng Li proved Green's Problem 27**: the smallest set A in Z/pZ in which every sum a+b has a second representation has size of order (log p)². See his paper ([Zenodo 25440649](https://zenodo.org/records/25440649)) and his [Lean formalization](https://github.com/lang1lang1/Green-Problem-27).

This repository gives a **different, self-contained proof of the lower bound m(p) ≥ c(log p)²**, machine-checked in Lean 4:

- **Short.** The paper is 6 pages ([PDF](Green27.pdf), [Markdown](PROOF.md)).
- **Independent of Li's code.** The Lean development depends only on Mathlib and uses no theorem or file from Li's project. The only things shared are the statement definitions (`NoUniqueSums`, `minimum`, `m`), which are character-for-character the same as Li's, so the theorem is literally the same claim.
- **Different method.**
  - Pascal slices replace the shortest-word reduction.
  - A difference graph and packing estimates replace frequency grouping.
  - The core counts sums by the endpoints of trails with distinct colors, by induction on sum length.

The upper bound m(p) = O((log p)²) is Li's and is not reproduced here.

**AI assistance.** This work was produced with AI assistance (OpenAI Codex with GPT-6.3 Astra, and Anthropic Claude) and checked in Lean. It has not been peer reviewed. The Lean statements are the reliable part; please read them before relying on the paper. We make no claim of priority beyond what is stated here.

## Theorems

| Lean declaration | Statement |
|---|---|
| [`Green27.Color.prime_lower`](SpotProgram/PrimeLower.lean) | For every prime p and nonempty A ⊆ Z/pZ with no unique pair sum, \|A\| ≥ c(log p)², with one absolute c > 0. The statement uses no project definitions. |
| [`Spot.Blueprint.problem27_by_paths`](SpotProgram/ColorFinish.lean) | ∃ c > 0, ∀ prime p ≥ 3, c(log p)² ≤ m(p), with m as defined in [Statement.lean](SpotProgram/Statement.lean). |

Both depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` ([audit.log](audit.log)). The source has no `sorry`, `admit` or `native_decide`. An independent kernel check (lean4export plus Nanoda) accepted all 21,571 declarations ([verify.log](verify.log)). The proof of the set theorem is 37 modules and 5,423 lines ([measure.log](measure.log)).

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
lake build SpotProgram
lake env lean Audit.lean   # prints the statements and their axioms
```

The project uses Lean 4.35.0 ([lean-toolchain](lean-toolchain)) and the pinned Mathlib in [lake-manifest.json](lake-manifest.json). [check](check) reruns the independent kernel replay; it needs `lean4export` and `nanoda`.

## License

Apache 2.0.
