# Kernel computations for the last seven cases

OpenAI Codex GPT-6 developed this extension. GigaChat 4 708B (cloud.ru) selected PC-657, analyzed the earlier results, started the Lean formalization and proposed the singleton auxiliary theorem.

[EdgeHybridTarget](EdgeHybridTarget.lean) proves the statement of PC-657 conditional on five Boolean equalities. All five have now passed and [EdgeFinal](EdgeFinal.lean) combines them. All counts below are diagnostic estimates of verification work. The hypotheses refer to lists and tests defined in Lean. One test can cover several geometries.

| Hypothesis | Cases | Rows after reduction | Replay after the analytic and refined checks |
|---|---|---:|---|
| diags | 11232, 11223, 11133 | 8,718 | `bash research/check_shared.sh` |
| single | 10322 | 8,718 | `bash research/check_single.sh` |
| center | 11233 | 17,179 | `bash research/check_center.sh` |
| w2 | 11323 | 18,698 | `bash research/check_layers.sh` |
| w3 | 11333 | 36,849 + 14,750 | `bash research/check_hybrid.sh` |

[EdgeAnalytic](EdgeAnalytic.lean) proves `checkArity 2 = true` unconditionally. The scripts above generate independent modules and then combine the pieces. Passing mask numbers to one of the first three triple scripts restricts the replay to those masks. For a wing script, pass packed right-arm codes after the middle degree. The full computations can be very long. The conditional theorem alone does not verify the entries of this table.

## Completed one-diagonal calculation

After `bash research/check_single.sh`, run `bash research/check_single_closed.sh`. The [one-diagonal theorem](EdgeSingleClosed.lean) proves the local budget for key 10322 with the usual edge, ordering, defect and layout hypotheses. There is no remaining numerical premise for this case. The theorem `Refined.after_single` gives the full PC-657 conclusion under the other four equalities. The [axiom reports](single_closed_output.txt) cover the combined arithmetic theorem, the geometric result and this conditional conclusion. All five one-diagonal slabs have been checked by the Lean kernel. The two-diagonal calculation discharges another three triples.

## Completed two-diagonal calculation

After the preceding one-diagonal checks, run `bash research/check_shared.sh`, `bash research/check_intrinsic.sh base` and `bash research/check_intrinsic.sh shared`. All ten shared slabs have passed. [EdgeSharedClosed](EdgeSharedClosed.lean) proves the local budget for 11232, 11223 and 11133 and gives the joint estimate with explicit constants under just three equalities. At this stage the remaining cases are 11233, 11323 and 11333. The [axiom reports](intrinsic_output.txt) cover the shared arithmetic result, the [walk estimates](intrinsic.md) and the reduction of the count bound.

## Completed central calculation

After the two diagonal calculations, run `bash research/check_center.sh` followed by `bash research/check_intrinsic.sh center`. All ten central slabs have passed. [EdgeCenterClosed](EdgeCenterClosed.lean) proves the local budget for 11233, leaving just 11323 and 11333 for both the local count bound and the joint estimate. See [the axiom reports](center_closed_output.txt).

## Completed degree-two layer calculation

After the preceding calculations, run `bash research/check_layers.sh` followed by `bash research/check_intrinsic.sh layers`. The 50 ordered pairs in eight modules passed in the kernel. [EdgeLayerClosed](EdgeLayerClosed.lean) proves the case 11323, the count bound conditional only on the hybrid check, and the joint estimate under this same hypothesis. See [the axiom reports](layer_closed_output.txt).

Once the hybrid family is built, run `bash research/check_intrinsic.sh final` to check the additional consequences independently of the main linker. This invocation passed with only standard axioms. See the [final reports](kernel_final_output.txt).

## Three layers for each outer child

[EdgeWingLayers](EdgeWingLayers.lean) expresses each of the 45 private weight vectors as the mean of three vectors $1+3\mathbf 1_S$ with $|S|=2$ or $3$. A color with weight four belongs to every set. A color with weight one belongs to none. Assign successive weight-two colors to layers 1, 2, 3, 3. The kernel checks both the sizes and the vector identities.

Fix both diagonal palettes and the middle weight. Bilinearity gives the same nine-term average for [all counts](EdgeWingLayerCount.lean), including intermediate bans. If the original total is $Z$ and the nine totals are $Z_i$, the normalized mixture coefficients are $Z_i/(9Z)$. The [convexity proof](EdgeLayerJensen.lean) and [transfer](EdgeLayerFixed.lean) use a common panel and envelope parameter across all nine terms. This permits testing just 20 vectors per side. [EdgeLayerSound](EdgeLayerSound.lean) justifies the sorting and exchange reductions.

For middle degree two, run `PYTHONPATH=. python3 research/layer_certificate.py --all` to check 200,000 rows using integer inequalities. Omit `--all` for the 18,698 sorted rows. Both runs give a worst rounded score of approximately −0.01134705 against −0.008. The 19 panels in [layer323.txt](research/layer323.txt) are fixed inputs. The optional `--fit` search overwrites this file and is unnecessary for verification. The independent diagnostic cannot discharge the Lean hypothesis. For the original 89,515-row alternative use `bash research/check_wing.sh 2` and [EdgeKernelTarget](EdgeKernelTarget.lean). For the original w3 calculation use `bash research/check_wing.sh 3`.

## Returning to the original rows for middle degree three

Some layer rows exceed the allowed score. These rows are artificial extremal configurations. We can use [the following disjunction](EdgeHybridBound.lean) for each panel and each ordered layer row.

* The layer passes the panel.
* Every compatible pair of original weight vectors passes the panel.

A compatible vector has weight four only on high colors and weight one only on low colors. The [support lemma](EdgeHybridBound.lean) proves that every layer produced from an original vector satisfies this necessary condition. If even one of the nine layer rows uses the second alternative, the original pair passes directly. Otherwise all nine pass and the convex mixture argument applies. No equivariance of the choice of the three layers is required. The compatibility relation itself is preserved by [color permutations](EdgeHybridPerm.lean) and [reversal](EdgeHybridSymmetry.lean).

[The executable predicate](EdgeHybridTest.lean) uses the same 35 panels as the original degree-three computation. It checks all panels on a layer row first. If any test fails, it checks all panels on each compatible original row. [The example](EdgeHybridExample.lean) exercises this second path. Run `PYTHONPATH=. python3 research/hybrid333.py` for an independent integer diagnostic. Among 36,849 ordered layer rows, 284 failures have two high colors on both sides and 153 have two on one side and three on the other. The respective inverse sets have sizes five and ten, giving 14,750 additional row checks. All passed in Python. These counts include repetitions and exclude order checks. They do not imply an equal reduction in elapsed time.

The [hybrid driver](research/check_hybrid.sh) accepts explicit pairs such as `28_7` or `all` for the final combination. With no arguments it runs all 50 pairs and their combination. The `types` mode checks the combination under explicit hypotheses.

## A parameter per child and switch position

For profile $(2,3,3)$, keep the two shared sites and the single private grandchild of the central child. Expand the other private sites as in [the two-diagonal argument](shared_bound.md). The center has all five colors available before the bans and carries weight $2-\mathbf1_{b\in T}$ at color $b$, with $|T|=2$. Both wing palettes and both diagonal lists have size three. The five masks have 100,000 tuples before sorting.

Let $i$ be the child visited and $k$ the number of switches already made. For a given switch use the same $u_{ik}$ on every row in the mixture. The integer parameters $100u_{ik}$ in child order left, center, right are
$$
\begin{pmatrix}
186&175&154\\
178&164&145\\
166&157&143
\end{pmatrix}.
$$
The three columns correspond to $k=0,1,2$. [EdgeStageLink](EdgeStageLink.lean) proves that counting completed children on a directed cube edge gives its step number in every order using that edge. Thus the six-order average can still be evaluated by summing twelve edge charges with their multiplicities. [EdgeStageBudget](EdgeStageBudget.lean) applies the envelope to each step separately. [EdgeCenterLayout](EdgeCenterLayout.lean) proves the geometric reduction.

The [45-panel integer witness](research/stage233.txt) passed `python3 research/stage_check.py` on all 100,000 rows. The largest rounded score divided by the normalizing factor was approximately −0.008030678 against the required upper bound −0.008. The diagnostic uses integers for acceptance. Floating-point search in [stage_fit.py](research/stage_fit.py) is optional.

## Reversing the two wings

In profiles $(3,h,3)$ with both shared sites present, exchange the two wing weights and their diagonal lists. The center sum is unchanged under this exchange if the left and right bans are exchanged too. The cube edge sum is invariant under the same coordinate permutation since the two degrees are equal. [EdgeWingSwap](EdgeWingSwap.lean) proves equality of the complete verification functions.

Order the two wings by the label
$$
w(0)+16w(1)+256\mathbf1_{0\in A}+512\mathbf1_{1\in A}
$$
for weight $w$ and diagonal list $A$. This label survives every permutation of colors fixing 0 and 1. Hence [EdgeWingOrder](EdgeWingOrder.lean) can impose this orientation before sorting colors. Ties are retained. [EdgeWingTest](EdgeWingTest.lean) proves coverage using the arm dictionaries. [EdgeWingPrune](EdgeWingPrune.lean) proves that the base-32 column order implies the corresponding order on the leading digit and on the two leading digits. This allows rejection of entire groups before the score calculation.

Run `PYTHONPATH=. python3 research/wing_counts.py` for independent counts. Orientation reduces 172,812 rows to 89,515 for $h=2$ and 342,911 to 177,630 for $h=3$. The generator uses these ordering conditions to subdivide proofs. Lean verifies every skipped group.

## Natural-number evaluation of the panel bound

[EdgeNatScore](EdgeNatScore.lean) represents an intermediate signed quantity as a pair of natural numbers $(p,n)$ with value $p-n$. Pairs need no normalization. Addition and subtraction rearrange the components, and multiplication expands the product. In the squared term the absolute value is $(p\mathbin{\dot-}n)+(n\mathbin{\dot-}p)$, where the dotted operations are truncated natural subtraction.

For a positive denominator $d$ the evaluator uses $q=(a+d-1)\mathbin{\mathrm{div}}d$. The inequality $a\le qd$ implies $\lceil x/d\rceil\le q$ for every integer $x\le a$. The first numerator is a square. For the second one it suffices to replace the quadratic form $D$ by $\max(D,0)$ before multiplying by the nonnegative factor $1000R$. Thus the implication in [EdgeNatBound](EdgeNatBound.lean) works even for arbitrary moment records. The evaluator checks both interval endpoints are at most 1000 before relying on truncated subtraction in $1000-r$ and $2000-r$. The last comparison moves the negative part of $G$ to the right side of the inequality.

[EdgeNatWing](EdgeNatWing.lean) also evaluates the label and column order with mask bits. The kernel checks that these expressions coincide with the original definitions. The generated lemmas still state the original Boolean tests. The choice of evaluator changes their proofs only.

[EdgeNatRows](EdgeNatRows.lean) applies the same sufficient bound to the other three families. [Sample checks](research/NatRowsSmoke.lean) exercise all three. The scripts for individual masks can also generate the original proofs by passing `--direct` to the Python generator after the mask number.

To compare the evaluators after the refined build, run the following commands at the repository root.

~~~sh
source ./lean_env.sh
LEAN_PATH="$PWD/.lake/pc657:$LEAN_PATH" lean -j1 -DwarningAsError=true research/BenchWing.lean
~~~

[The benchmark](research/BenchWing.lean) checks the same two blocks in alternating order. Timing depends on hardware and concurrent load. The benchmark is separate from the exhaustive proof.

## Explicit cube charges

[EdgeNatCube](EdgeNatCube.lean) names the eight vertex counts of the switch cube. The charge on a directed edge with endpoint counts $A,B$, intersection count $C$ and degree $d$ is represented by the pair
$$
\left(d(50000 Z+5U^2\max(A,B)),\quad d U\lfloor\sqrt{10^6 C Z}\rfloor\right).
$$
The difference equals the integer charge exactly. First and last edges occur twice, and middle edges occur once. The proof of `bill_val` identifies the sum with the original cube formula for arbitrary tables. The lemma `pos_round` verifies that truncating the difference below at zero before dividing by 300 and rounding up gives the same natural cost as rounding first and then truncating. [EdgeNatTimed](EdgeNatTimed.lean) proves the indexed formula for arbitrary step-dependent parameters.

[EdgeCubeWing](EdgeCubeWing.lean) replaces the diagonal cardinality checks by the cell formula using membership in the list of three-element masks. [EdgeCubeRows](EdgeCubeRows.lean) and [EdgeCubeTests](EdgeCubeTests.lean) apply the same idea to the three reduced certificates, including masks for absent diagonals and the maximum over three degree assignments. [CubeSmoke](research/CubeSmoke.lean) exercises these three applications. [BenchCube](research/BenchCube.lean) compares the two implementations with identical panel arithmetic. Run each file separately with the Lean command above, substituting the corresponding file name. The original row propositions remain unchanged.

For counts by right weight and mask use `PYTHONPATH=. python3 research/wing_work.py`. The diagnostic counts only rows that reach the score test. A block with zero such rows still requires the kernel to verify its sorting or orientation exclusions.

## Right weights and restartable builds

[EdgeWingLive](EdgeWingLive.lean) computes the exact list of right weights for which some three-color mask makes the leading column digits nonincreasing. It proves that the 15 weights on this list suffice for every middle tree and panel list. The other 30 weights fail the ordering test for every right mask. This accounts for 60 omitted module builds across the two profiles.

[The block driver](research/wing_blocks.py) groups middle-weight lemmas by estimated workload and compiles them in separate Lean modules. Each piece keeps all 45 left-weight checks belonging to each selected middle weight. The parent imports the results and proves the original right-weight theorem. Even if the workload estimate were wrong, the parent proof still requires every branch. No numerical estimate enters a Lean proposition.

* Run `PYTHONPATH=. python3 research/check_wing_blocks.py` to compare the full theorem texts before and after splitting, including the 30 excluded weights in each profile. The split gives 57 auxiliary modules for degree two and 109 for degree three. The maximum estimated count is 1,800 rows per module. A small right-weight proof may stay in one module.
* After the refined build run `bash research/check_wing_import.sh` for a short import and reuse test. A special split isolates the four surviving rows at degree three, right weight 279569 and mask 28. The test also checks the other six middle weights for this mask by reduction of the ordering predicate.
* Rerun e.g. `bash research/check_wing.sh 3 74818` to resume a single weight. A previously compiled part can be reused only with matching digests for the generated text, build outputs, log and local proof dependencies, with the same Lean version and search path. The parent is always rebuilt. This is a local build cache and assumes the underlying environment and caches are trusted. Set `PC657_FRESH=1` to recheck every part from source, or build in a clean directory for independent reproduction.

## Restarting interrupted calculations

For trusted local builds, the [restart driver](research/resume_kernel.py) can record completed modules from the five original drivers. Run `source lean_env.sh` first. The default checkpoint folder is `.lake/kernel-checkpoints`.

* `python3 research/resume_kernel.py snapshot` records completed files with the generated source and expected axiom report. Use this only for modules you built yourself in the current environment. It does not replace an existing fingerprint.
* `python3 research/resume_kernel.py status` checks saved fingerprints. The counts here refer to modules. For instance eight modules contain the 50 degree-two layer pieces.
* After the previous worker stops, `python3 research/resume_kernel.py resume hybrid` checks missing or changed modules and rebuilds the final combination. Use `shared`, `single`, `center` or `layers` for the other families. Omit the family argument to run all five in sequence. Adding `--only EdgeHybridP28_7` to the hybrid command checks only that module and skips the combination.

Each new proof is compiled in a staging directory. Matching requires identical generated input, proof artifacts, local base fingerprint, search path and Lean version. This is a local restart facility. It assumes a trusted toolchain and base modules. Use the clean build instructions above for independent verification.

## Final assembly

After `bash check_refined.sh`, run `bash research/check_partial.sh` at any stage of the five arithmetic builds. The [partial linker](research/partial_kernel.py) imports the available proof modules, collects the remaining generated propositions into one explicit structure per incomplete family and checks `pc657_of_pending` against the conclusion copied from Challenge.lean. The count of imported pieces measures declarations, which differ greatly in cost. Each missing piece is a hypothesis. The generated file `.lake/pc657/EdgePending.lean` is a local snapshot. Rerun the command after more modules finish. The final proof does not import this snapshot.

The script `check_refined.sh` runs [the assembly test](research/check_assembly.py). It extracts the exact propositions of 55 generated blocks and checks in Lean that the five combination proofs work under these explicit hypotheses. This covers the original two wing profiles. A [second test](research/check_layer_assembly.py) checks the replacement for w2 under the 50 exact piece hypotheses. Neither test establishes its hypotheses.

After successful builds of all five families run `bash research/link_kernel.sh`. This script copies the goal from Challenge.lean, checks that the conditional result uses the same conclusion and generates a new declaration in EdgeFinal.lean under the build directory. It imports only proof modules, applies the conditional theorem to the five computed equalities and checks the axiom report. Missing modules cause an explicit failure. The final assembly passed and leanchecker replayed the resulting declaration. The challenge file contains the original problem placeholder and is never imported by the proof.
