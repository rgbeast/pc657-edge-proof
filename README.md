# PC-657 · Two-step contraction for square-lattice five-colorings

[Manuscript PDF](edge_proof.pdf) · [LaTeX source](edge_proof.tex) · [Proof and calculation](edge_proof.md) · [Internal review](review.md) · [Prior work](literature.md) · [Research log](log.md)

**Proposed computer-assisted solution of the mathematical problem.** For any finite region, any admissible pair of exteriors differing only at $y$, and any nonempty observation set $U$, the joint marginal distance satisfies

$$
d_{\rm TV}(\mu^U_\tau,\mu^U_{\tau'})
\le \min\{1,4(124/125)^{\lfloor(d(y,U)-1)/2\rfloor}\}.
$$

This implies [PC-657](https://openrsi.foundation/openrsi-physics/#commons/p/PC-657) with $C=125/31$ and $c=\log(125/124)/2$. The bound is independent of the observation size, width, holes and connectivity. It measures distance to the single defect. The argument uses no free-end strip lemma or weak mixing input from [Danilo Hernandez's #563](https://github.com/OpenRSI-Foundation/physics-commons/issues/563).

One changed edge can generate more than one outgoing change in expectation after one step. After two steps a common-mixture calculation bounds the total charge by 124/125. The same argument bounds the expected number of disagreements in one full coupling by 500 per changed edge. The paper includes an exponential weight version.

**Status.** The mathematical proof uses a C++ integer certificate. Lean reduces the registered joint estimate to a finite family of explicit Boolean tests on integers. The exhaustive evaluation is external. The registered Lean target remains unproved in the kernel. The mathematical argument is offered for review.

## Reproduce the principal result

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

## Lean verification and the remaining gap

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

**Current formal endpoint.** The theorem [PC000657.Edge.joint_of_integer](EdgeVerify.lean) derives `Joint (4/(124/125)) (Real.log (125/124)/2)` assuming `IntegerChecks` for each entry and panel. This hypothesis contains only finite tables, with a specified Boolean integer test. No unknown real parameters, regions or schedules remain. [Kernel examples](EdgeExamples.lean) run as part of `./check_book.sh` and check two individual tables and one false score. The outstanding obligation is to prove universal success of the evaluator. The external C++ implementation performs exhaustive enumeration. Its agreement with Lean on all inputs and its execution have no kernel proof. See Sections 3 and 5 of the manuscript. The weighted transport consequence remains a written proof. The edge scripts default to two Lean threads. Set LEAN_JOBS=1 for serial execution.

* The [registered checker run](check_output.txt) timed out after 1,800 seconds. Its target is the unconditional theorem `fiveColorStrongSpatialMixing`. The conditional reduction and the external enumeration are offered for written review. To reproduce the official check run `python3 -I /path/to/PC-000657/tests/verifier/check.py "$PWD/submission"` with the upstream verifier and its lean directory. [Challenge.lean](Challenge.lean) is the unmodified problem reference with the original placeholder. It is never imported into the proofs.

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
