# PC-657 · Two-step contraction for square-lattice five-colorings

[Manuscript PDF](edge_proof.pdf) · [LaTeX source](edge_proof.tex) · [Proof and calculation](edge_proof.md) · [Internal review](review.md) · [Prior work](literature.md) · [Research log](log.md)

**Lean 4.35.0 proof.** Start with [the theorem](lean/EdgeFinal.lean), [the stronger bounds](lean/EdgeWalkFinal.lean) or [the build instructions](lean/README.md). The `lean/` directory contains all 304 modules exactly as checked in the clean rebuild. The files at the repository root support the original reduction, numerical checks and certificate generation.

To check the complete proof and compare the statement with the registered definitions, run these commands from a fresh checkout with Lean and Mathlib configured as described in [the verification record](kernel_result.md).

~~~bash
bash lean/build.sh
bash research/check_statement.sh "$PWD"/lean/build.*/
~~~

**Result.** For any finite region, any admissible pair of exteriors differing only at $y$, and any nonempty observation set $U$, the joint marginal distance satisfies

$$
d_{\rm TV}(\mu^U_\tau,\mu^U_{\tau'})
\le \min\{1,4(124/125)^{\lfloor(d(y,U)-1)/2\rfloor}\}.
$$

This implies [PC-657](https://openrsi.foundation/openrsi-physics/#commons/p/PC-657) with $C=125/31$ and $c=\log(125/124)/2$. The bound is independent of the observation size, width, holes and connectivity. It measures distance to the single defect. The argument uses no free-end strip lemma or weak mixing input from [Danilo Hernandez's #563](https://github.com/OpenRSI-Foundation/physics-commons/issues/563).

One changed edge can generate more than one outgoing change in expectation after one step. After two steps a common-mixture calculation bounds the total charge by 124/125. The same argument bounds the expected number of disagreements in one full coupling by 500 per changed edge. The paper includes an exponential weight version.

**Lean kernel proof completed locally.** [The final theorem](EdgeFinal.lean) proves the registered statement without additional hypotheses. The [verification record](kernel_result.md) gives the exact environment, scope and reproduction steps. The [final reports](kernel_final_output.txt) list only the standard axioms. All 83 case keys are covered. The [local run of the official verifier](official-submission/README.md) on a separate single-file version timed out at both 1,800 and 43,200 seconds. Neither run gave a passing checker verdict.

The [clean build](clean_build.txt) of the [source archive](PC657-kernel.zip) and the [statement comparison](statement_output.txt) passed on 19 December 2026. For the full formal replay with regenerated certificates run `bash check_complete.sh` from a clean tree. The standalone Lean source archive also supplies a generator-free replay. The C++ calculation and the earlier submission below document the original approach.

## Reproduce the original numerical certificate

Run from this directory with Bash, GCC with C++17 and signed 128-bit integers, and Python 3.9 or later. No optimization package, GPU or network is needed.

~~~sh
./check_edge.sh
./check_edge_audit.sh
~~~

The first command verifies [the witness](edge_certificate.txt) with [the integer checker](edge_certificate.cpp). Expect [83 cases, 12,137,115 rows, zero failures](edge_output.txt). The second command repeats it and runs [a separate numerical enumeration](edge_audit.cpp), [coordinate coverage and negative controls](edge_review.py). See the [second enumeration](edge_audit_output.txt) and [review output](edge_review_output.txt). The second enumeration uses floating point solely as a diagnostic. The primary check uses integer arithmetic for every acceptance decision. The [search for parameters](research/README.md) used SciPy. Reproducing a particular search trajectory is unnecessary for checking the supplied witness.

The longer run below removes the wing and color symmetry shortcuts and uses orders of the actual children. It directly targets the table family in the Lean reduction.

~~~sh
./check_all_tables.sh >full_run.txt 2>&1
python3 table_count.py full_run.txt
~~~

Expect [80,524,280 tables, zero failures](all_tables_output.txt). The [count check](table_count.py) independently computes the size of each family. A child of degree $d$ with $s$ shared neighbors has $3-d$ singleton masks and $d-s$ pair masks. The numbers of multisets are $\binom{4+3-d}{3-d}$ and $\binom{9+d-s}{d-s}$. Multiply over children and include $10^{e+f}$ for the diagonal masks. This counts tables before any color sorting or wing exchange.

Run `./paper.sh` with Pandoc and pdfLaTeX to regenerate both the LaTeX source and the PDF from `edge_proof.md`. To compile the supplied LaTeX directly, run `pdflatex edge_proof.tex` twice.

## Earlier Lean reductions

Use Lean 4.35.0 and a built Mathlib v4.35.0 checkout with its dependencies. With Lean on PATH, set `MATHLIB_DIR` to the checkout directory. Alternatively, set `LEAN_ENV` to a Physics Commons environment containing the Elan toolchain and PhysLean, or a directory containing `toolchain/bin/lean` and `mathlib4`. The default environment root is `/opt/lean-env`. The C++ certificate checks above do not require Lean.

~~~sh
./check_edge_lean.sh
./check_book.sh
python3 combine_lean.py .lake/rebuilt
cmp .lake/rebuilt/Solution.lean submission/Solution.lean
~~~

[Module output](edge_lean_output.txt) and [combined file output](combined_output.txt) report only propext, Classical.choice and Quot.sound. The single file [submission/Solution.lean](submission/Solution.lean) combines these modules in dependency order. The project-root Solution.lean is the earlier foundation. Run `./check_combined.sh` to check the combined file directly.

* [EdgeLists](EdgeLists.lean) proves the sublist identity for arbitrary tests and the simultaneous normalization of the count coordinates. [EdgeDual](EdgeDual.lean) proves the normalized overlap bound and quadratic criterion for arbitrary finite mixtures. [EdgeInterval](EdgeInterval.lean) proves endpoint interpolation and square-root rounding. [EdgeScale](EdgeScale.lean) verifies the algebra of the scaled integer comparison.
* [EdgeCoupling](EdgeCoupling.lean) proves the discrepancy decomposition for joint laws. [EdgePath](EdgePath.lean) verifies the child comparison and averaging of switching chains. [EdgeCombine](EdgeCombine.lean) combines row tests and charges into a two-step bound for abstract mixtures.
* [EdgeDelete](EdgeDelete.lean) proves the event-count bijection after deleting a vertex, the exact decomposition of the joint law, agreement when the exposed colors match and a bound by the outgoing degree times a single-edge charge. These hold directly for lattice pins.
* [EdgeMass](EdgeMass.lean) proves feasibility for arbitrary pins and the common-count formula. [EdgeCavity](EdgeCavity.lean) identifies the mismatch weights from the union of the two configuration sets. [EdgeOrder](EdgeOrder.lean) realizes a sequence of child switches and extracts an order at most as expensive as its average. [EdgeBudget](EdgeBudget.lean) derives the two-step TV comparison from an inequality on counts.
* [EdgeCost](EdgeCost.lean) bounds the average cost from the three normalized counts of each switch. [EdgeBridge](EdgeBridge.lean) combines the envelope with endpoint tests, handles zero discrepancy and leaf cases, and feeds the bound into [EdgePins](EdgePins.lean) for the induction and the official exterior convention.
* [EdgeWords](EdgeWords.lean) and [EdgeProject](EdgeProject.lean) reduce all counts to the same table of child assignments. [EdgeNormalize](EdgeNormalize.lean) proves how a raw nonnegative decomposition of that table yields the common probability mixture.
* [EdgeFreeze](EdgeFreeze.lean) conditions on the exterior of the two generations and counts completions by a product over distinct second-generation sites. [EdgeArity](EdgeArity.lean) proves that each such site has one or two parents and at least one more available color than parents.
* [EdgeFactors](EdgeFactors.lean) expands the products over minimal sublists and constructs the common probability mixture. [EdgeLocal](EdgeLocal.lean) reduces the required inequalities to tests on independent minimal lists. [EdgeSlots](EdgeSlots.lean) proves auxiliary root, degree and color-count identities for the next reduction.
* [EdgeDiagonal](EdgeDiagonal.lean), [EdgeTriple](EdgeTriple.lean) and [EdgeShapes](EdgeShapes.lean) locate shared sites, prove the degree ranges including missing diagonals, and orient the children by diagonal flags and degrees.
* [EdgeKeys](EdgeKeys.lean) enumerates 83 distinct keys. [EdgeMasks](EdgeMasks.lean) constructs a permutation sending the incoming colors to 0 and 1 and the other forbidden root colors to the prescribed mask. [EdgeCoverage](EdgeCoverage.lean) matches every active edge comparison to a key.
* [EdgePanels](EdgePanels.lean) proves interval coverage. [EdgeBook](EdgeBook.lean) contains all 315 intervals. The kernel checks the ordered keys, interval partitions, positivity of M and N, and the bound on U. The module script checks the translation from the integer file using [generate_book.py](generate_book.py). The optional [negative tests](check_book.sh) alter a key, an interval boundary and a positive coefficient in temporary copies.
* [EdgeStar](EdgeStar.lean), [EdgeArms](EdgeArms.lean) and [EdgeSum](EdgeSum.lean) split the grandchild product into disjoint parts and sum over the center color. Pins become singleton factors. A shared site contributes once, even when the parent colors coincide.
* [EdgeCodes](EdgeCodes.lean) and [EdgeTables](EdgeTables.lean) encode each arm by sorted five-bit masks under any color permutation. [EdgePrices](EdgePrices.lean) and [EdgeReduction](EdgeReduction.lean) transfer the normalized counts, costs and score to these tables.
* [EdgeIndex](EdgeIndex.lean), [EdgeFixed](EdgeFixed.lean), [EdgeAverage](EdgeAverage.lean) and [EdgeFinite](EdgeFinite.lean) replace the lattice by indexed positions and average over all permutations of the actual children.
* [EdgeRounding](EdgeRounding.lean) bounds the average by the rounded integer charge. [EdgeChecks](EdgeChecks.lean) fixes the means and proves finiteness of the table type. [EdgeInteger](EdgeInteger.lean) implements integer counts, square roots and charges. [EdgeIntScore](EdgeIntScore.lean) proves soundness of both ceiling divisions in the scaled score.

**Submitted formal endpoint.** The theorem [PC000657.Edge.joint_of_integer](EdgeVerify.lean) derives `Joint (4/(124/125)) (Real.log (125/124)/2)` assuming `IntegerChecks` for each entry and panel. This hypothesis contains only finite tables, with a specified Boolean integer test. No unknown real parameters, regions or schedules remain. [Kernel examples](EdgeExamples.lean) run as part of `./check_book.sh` and check two individual tables and one false score. This earlier approach left universal success of that evaluator open. The completed proof uses additional reductions. The external C++ implementation performs exhaustive enumeration. Its agreement with Lean on all inputs and its execution have no kernel proof. See Sections 3 and 5 of the manuscript. The weighted transport consequence remains a written proof. The edge scripts default to two Lean threads. Set LEAN_JOBS=1 for serial execution.

### First local kernel extension after submission

After rebuilding the modules with `./check_edge_lean.sh`, run `./check_kernel.sh`. This extension is separate from the submitted combined file. It uses Lean 4.35.0 with warnings treated as errors and a single worker for the large reductions.

[EdgeEnumerate](EdgeEnumerate.lean) enumerates sorted arm codes and proves the membership characterization. [EdgeTraverse](EdgeTraverse.lean) proves that the Boolean traversal visits every admissible table, including all allowed diagonal masks. [EdgeSingle](EdgeSingle.lean) specializes coverage to one child. [EdgeSingles](EdgeSingles.lean) discharges all twelve one-child entries by kernel reduction. The generator chooses batch boundaries. Lean proves that the batches cover each list through its end and match the one-child entries of the actual book.

[EdgeKernel](EdgeKernel.lean) proves `check_one` unconditionally. The theorem `ssm_of_two_three` proves the requested existential statement with exactly two remaining hypotheses, `checkArity 2 = true` and `checkArity 3 = true`. Each is a closed Boolean computation. The [axiom reports](kernel_output.txt) contain only the three standard axioms. These reports describe dependencies and do not discharge the two hypotheses.

| Children | Keys | Tables | Table-panel tests | Exhaustive check |
|---:|---:|---:|---:|---|
| 1 | 12 | 2,580 | 4,780 | Lean kernel and C++ |
| 2, one degree zero | 6 | 45,150 | 87,500 | Lean kernel by symmetry and C++ |
| 2, mask 2, no shared site, both degrees 1 | 1 | 22,500 | 45,000 | Lean kernel by symmetry and C++ |
| 2, remaining | 23 | 741,550 | 3,312,900 | C++ |
| 3 | 41 | 79,712,500 | 474,699,375 | C++ |

Counts are external bookkeeping from `table_count.py` and the certificate headers. [EdgeMessages](EdgeMessages.lean) proves that a factored evaluator agrees with the original one for all inputs. [EdgeMessageTests](EdgeMessageTests.lean) exercises both on a three-child example and checks rejection of a corrupted score. The optimized evaluator uses two color sums per outer arm that are independent of the central color. No external calculation is imported into these proofs.

### Color symmetry and the two-child proofs

Run `./check_orbits.sh` after `./check_kernel.sh`. The intermediate endpoint [ssm_pending](EdgeProgress.lean) needs `pendingPairs.all Pool.entry = true` and `Cube.all = true`. The former covers the remaining 23 two-child entries. The latter covers 41 three-child entries. See the [axiom reports](orbit_output.txt). The submitted file remains unchanged.

* [EdgeRelabel](EdgeRelabel.lean) proves invariance of the complete integer test, including the two rounded divisions, under permutations fixing 0, 1 and the missing set setwise. [EdgeOrbit](EdgeOrbit.lean) constructs the relabeled table including a fresh sorting of every mask list. [EdgeCanonical](EdgeCanonical.lean) minimizes a weighted sum of color columns over counterexamples. A swap of an inverted pair of available colors strictly decreases this sum. Thus any failure has an ordered representative.
* [EdgeCompact](EdgeCompact.lean) retains the five weights per arm together with the shared masks. [EdgePool](EdgePool.lean) checks the packed dictionary proposed by [generate_pool.py](generate_pool.py) against all valid arms and verifies all five digits of every decoded weight. [EdgeDictionary](EdgeDictionary.lean) proves sufficiency of this traversal. Even extra dictionary entries could only make the proof obligation stronger.
* [EdgePair](EdgePair.lean) covers pairs without a shared diagonal. [EdgePairFast](EdgePairFast.lean) replaces the two permutations by an explicit sum and represents each forbidden color by subtracting its weight. [EdgePairZero](EdgePairZero.lean) specializes the column comparison. The six generated proofs from [generate_pair.py](generate_pair.py) cover 9,076 ordered weight tables representing 45,150 original tables. Each final batch covers the entire remaining suffix.
* [EdgePairSwap](EdgePairSwap.lean) proves that independent arms of equal degree may be exchanged. The orientation key uses only weights at colors 0 and 1 and survives all subsequent color permutations. [EdgeMoments](EdgeMoments.lean) expands the quadratic term into three centered moments shared by the panels. The [first active pair](EdgePair211.lean) has 2,795 ordered tables, of which 1,566 suffice after orientation. Equal orientation keys are allowed in both directions.
* [EdgeCube](EdgeCube.lean) proves that the 18 steps in the six orders of three children are the 12 directed transitions of a cube. The first and last transitions each have multiplicity two. The six middle transitions each have multiplicity one. [EdgeOrbitTests](EdgeOrbitTests.lean) exercises a three-child panel and tests rejection of a corrupted coefficient, an incomplete dictionary and an inverted color order.

The counts from [orbit_counts.py](orbit_counts.py) use Burnside's lemma. For each permutation of the available colors other than 0 and 1, multiply the numbers of invariant arm weight vectors and invariant shared masks. Average over the permutations. Each column digit is twice an arm weight plus a membership bit and is at most 17, so base 32 distinguishes the columns. At that stage there were 166,940 ordered weight tables left for two children and 9,176,718 for three. These numbers describe how many tables require a score after filtering. They are external diagnostics. Lean proves coverage independently of the counts.

### Latest local endpoint and analytic reduction

From a clean checkout, run the following commands in order.

~~~sh
./check_edge_lean.sh
./check_kernel.sh
./check_orbits.sh
./check_analytic.sh
python3 analytic_counts.py
~~~

[ssm_dense](EdgeAnalytic.lean) now uses the unconditional theorem `pairs_complete` and requires only `denseTriples.all Cut.entry = true`. [The current pair list](pair_modules.txt) records the additional modules proved since the preceding endpoint. [EdgeFrontier](EdgeFrontier.lean) connects their conclusions to the actual entries of the book. [The collected axiom reports](analytic_output.txt) cover this extension. The counts printed by [analytic_counts.py](analytic_counts.py) measure the original table families and their color quotients. These counts are independent of the proofs.

[EdgeMatrix](EdgeMatrix.lean) reduces each two-child switch to row and column sums of a five-by-five matrix. [EdgeLinked](EdgeLinked.lean) constructs the matrix from the shared mask. When the two endpoint colors coincide, the common color is removed only once. [EdgeCut](EdgeCut.lean) computes three-child transitions by removing one or two forbidden contributions from each wing sum. It proves exact agreement of the resulting test with the original evaluator.

The [direct two-step estimate](sparse_bound.md) proves the local budget without a table comparison whenever the total outgoing degree is at most two. The key is an injection that repairs the changed endpoint of each coloring lost under a pin change. For three children with three outgoing edges, [a second estimate](EdgeThreeBudget.lean) combines the root count with the cost of each switch. Together these arguments let [EdgeDense](EdgeDense.lean) bypass twelve three-child cases corresponding to 9,483,125 original tables. [The pinned case](EdgeAMBound.lean) proves a contraction of 9/10 for any three-child geometry where each child already has a separate pin forbidding the target color.

[The two-color palette certificate](palette_bound.md) uses one set of 1,000 rows and 43 intervals to cover every triple with child degrees at most two, independently of all shared neighbors. This resolves 14 additional entries. The reduction is local to this draft.

[Keeping one private grandchild](private_bound.md) handles eight more entries with a degree-three child. The kernel certificate uses a different envelope parameter for each child and 1,795 sorted rows. This step covers 76 of 83 entries. The two diagonal calculations, the central calculation and the layer calculation below bring the total to 82. The number of entries is not proportional to verification time.

### Final reductions and kernel combination

Run `bash check_refined.sh` after the analytic checks to replay [the refined reduction](EdgeRefined.lean). The [axiom reports](refined_output.txt) cover this reduction. [The kernel target](EdgeHybridTarget.lean) derives the requested bound from five explicit Boolean equalities. See [the arithmetic checks](dense_checks.md) for the three reduced certificates and two symmetric profiles. The [one-diagonal result](EdgeSingleClosed.lean) discharges case 10322. The [two-diagonal result](EdgeSharedClosed.lean) discharges 11232, 11223 and 11133. The [central calculation](EdgeCenterClosed.lean) discharges 11233. The [layer calculation](EdgeLayerClosed.lean) discharges 11323. The hybrid calculation discharges 11333. [EdgeFinal](EdgeFinal.lean) combines all five certificates.

[Influence along walks](intrinsic.md) gives a joint bound independent of the observation set size and an incidence sum for multiple changed exterior sites. [EdgeWalkFinal](EdgeWalkFinal.lean) proves these consequences using the verified count bound.

* The [earlier checker run](check_output.txt) timed out after 1,800 seconds. Its target is the unconditional theorem `fiveColorStrongSpatialMixing`. That run concerned the historical conditional submission. To reproduce the official check run `python3 -I /path/to/PC-000657/tests/verifier/check.py "$PWD/submission"` with the upstream verifier and its lean directory. [Challenge.lean](Challenge.lean) is the unmodified problem reference with the original placeholder. It is never imported into the proofs.

## Supplementary results

The [physical strip proof](strip_rates.md) improves the width-two local rate from 5/9 to **11/31** and the width-three rate from 2/3 to **1/2**. [Sharp.lean](Sharp.lean) proves the two-row bound through the official joint marginals. [Square.lean](Square.lean) proves attainment for a single transition allowing two changed incoming pins. This makes no optimality claim for asymptotic decay from a single defect. The width-three enumeration and lattice identification remain external.

~~~sh
./check.sh
./check_strips.sh
./check_certificate.sh
python3 audit.py
~~~

See [standard Lean output](lean_output.txt), [supplementary Lean output](strip_output.txt), [strip certificate output](certificate_output.txt) and [small-domain audit](audit_output.txt). Only the strip supplement uses native_decide, in Certificate.lean. Its compiler axiom propagates to dependent results including Verified, Renaming, Physical and Sharp. The lower witness and the [earlier two-row half bound](two_rows.md) use standard axioms. See also the [proof guide](proof.md), [whole-column obstruction](width_limit.md) and [conditional boundary-growth argument](boundary_growth.md). These research directions are independent of the principal proof.

## Contributors

Grigory I. Rubtsov | Institute for Nuclear Research of the Russian Academy of Sciences | https://orcid.org/0000-0002-6106-2673 | rgbeast | solver

## Tools used and attribution

**GigaChat 4 708B (cloud.ru)** conducted the initial research and selection of PC-657, analyzed #563, built the initial Lean formalization and proposed the singleton-region auxiliary theorem. Its two original OpenCode sessions are retained privately. The public excerpts are linked below.

**OpenAI Codex GPT-6** completed the singleton proof and single-site equivalence, developed the strip estimates and the two-generation argument, found and checked the certificate, extended the Lean formalization, and prepared the manuscript, review and submission draft.

The [redacted research trajectory](trace/README.md) contains timestamped excerpts from all three sessions. Original session logs remain private. For submission and credit rules see the [Physics Commons instructions](https://openrsi.foundation/openrsi-physics/join.txt).
