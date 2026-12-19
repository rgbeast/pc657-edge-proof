# PC-657 · Kernel proof and verification record

Grigory I. Rubtsov, Institute for Nuclear Research of the Russian Academy of Sciences, [ORCID](https://orcid.org/0000-0002-6106-2673)

## Result

[EdgeFinal.lean](EdgeFinal.lean) proves `fiveColorStrongSpatialMixing` with the original quantifiers and no additional hypotheses. For the joint marginal of any nonempty observation set $U$, two admissible exterior colorings that agree off $y$ satisfy the stronger estimate

$$
d_{\mathrm{TV}}(\mu_s^U,\mu_t^U)\le
\frac{125}{31}\exp\left(-\frac{\log(125/124)}{2}d(y,U)\right).
$$

[EdgeWalkFinal.lean](EdgeWalkFinal.lean) proves this estimate and the [extension to multiple defects and internal walks](intrinsic.md). The stronger estimate is uniform in $|U|$ and in the shape and width of the region. Positive rates are given without an optimality claim.

## Evidence and scope

* Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, checked the modules in stages. The five arithmetic aggregates and the unconditional conclusions have [axiom reports](kernel_final_output.txt) containing only `propext`, `Classical.choice` and `Quot.sound`. The main dependency closure has 295 local Lean modules. Including the walk results gives 304.
* The local challenge file matches the saved verifier file byte for byte. Its Git blob ID `6aa71a8945c4bc051128b1b6144b5d6e1bac0820` matches both challenge entries of the saved task manifest. The definitions from the challenge namespace occur verbatim in Solution.lean. The final theorem statement was copied from the challenge and also typechecked as a separate Lean example using the completed theorem. The challenge placeholder never enters the proof.
* **Clean rebuild on 19 December 2026.** The unmodified [source archive](PC657-kernel.zip) (SHA-256 `0e89a079a90e10208e0a06ff44bf584d387968e87fb3f1f3a66c38f3e119e71e`) was extracted in a fresh directory. Its own build.sh ran from 09:23:52 to 15:51:35 UTC. It checked all 304 project modules with one Lean worker, using the prebuilt toolchain and Mathlib. No previous project objects were on the search path. All 304 output modules were present, in the expected build order. Both final logs matched the archived reports exactly. The [time-stamped build log](clean_build.txt) omits the absolute build path. The archive file checksums passed before and after compilation.
* **Statement comparison.** [StatementCheck.lean](StatementCheck.lean) imports EdgeFinal. A [script](research/check_statement.py) checks the Git blob of the registered file and verifies that the test source reproduces its definitions in a fresh namespace. The reference proof placeholder is replaced by the single term `fiveColorStrongSpatialMixing`. Lean accepted this direct application on the clean objects. It rejected both [negative controls](research/statement_controls.py), one reversing the exponential sign, the other adding one to the distance. See the [results](statement_output.txt). This tests definitional compatibility in Lean. It is a local check, independent of the single-file conversion. It does not constitute an external review of the model.
* In the earlier staged run, `leanchecker` also [replayed selected modules](kernel_replay_output.txt) including both final modules, with imports loaded.
* Python programs generate source declarations. Parameters were found by external searches. All inequalities and coverage conditions needed by the proof are verified in Lean. The separate C++ check, numerical experiments and earlier strip supplement are outside the proof dependency closure. The packed Lean sources contain no `sorry`, `admit`, `native_decide` or axiom declarations.
* The official Physics Commons verifier was run locally on a [single-file adaptation](official-submission/README.md) of the main proof. It [timed out](official-submission/check_output.json) after 1,800 seconds and [again](official-submission/check_output_12h.json) after 43,200 seconds with 0/1 targets accepted. The adaptation has no complete compilation result. The earlier submission and checker log concern the earlier conditional development. No external update was made.

## Reproduction

The shortest instructions use the standalone archive `PC657-kernel.zip`. Extract it and run `bash build.sh` from its PC657-kernel directory with the pinned Lean and Mathlib environment. It contains the exact generated source files used for this run, the module order, checksums and expected final reports. It does not require Python, C++ or the search tools.

To reproduce the build and the separate statement comparison from the review directory, run the following in Bash with unzip, Python 3, GNU coreutils and the Lean environment described in the archive. The wildcard selects only the newly created directory.

~~~bash
set -euo pipefail
work=$(mktemp -d "$PWD/replay.XXXXXXXX")
unzip -q PC657-kernel.zip -d "$work"
bash "$work/PC657-kernel/build.sh"
bash research/check_statement.sh "$work"/PC657-kernel/build.*/
~~~

Alternatively, from a clean copy of the full development, configure [lean_env.sh](lean_env.sh) and run `bash check_complete.sh`. This path regenerates certificates and uses the latest verified evaluators, so the generated proof terms can differ from the first run. It requires Python 3 and takes many hours. See [the computation guide](dense_checks.md) for resuming and [the source collector](research/pack_kernel.py) for the archive checks. The earlier single-file submission is a historical artifact.

For an additional replay of the final declarations after the full build, run `bash research/recheck_conclusion.sh EdgeFinal EdgeWalkFinal` with the Lean environment that provides leanchecker.

## Contributors

Grigory I. Rubtsov | Institute for Nuclear Research of the Russian Academy of Sciences | https://orcid.org/0000-0002-6106-2673 | rgbeast | solver

GigaChat 4 708B (cloud.ru) performed the initial investigation and problem selection, analyzed partial solution #563, started the Lean formalization and proposed the singleton auxiliary theorem. OpenAI Codex GPT-6 developed the subsequent proof, formalization, finite reductions, certificates and verification tools.
