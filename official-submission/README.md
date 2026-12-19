# PC-657 single-file verifier input

The [input](Solution.lean) targets `fiveColorStrongSpatialMixing`. It was generated from the first 295 modules through EdgeFinal of PC657-kernel.zip (SHA-256 `0e89a079a90e10208e0a06ff44bf584d387968e87fb3f1f3a66c38f3e119e71e`). The [generator](../research/official_single.py) combines source sections, merges groups of small computational lemmas into larger kernel reductions and omits the optional walk bound. The modular [kernel verification](../kernel_result.md) applies to the original source tree. The single-file version needs its own check.

## Reproduction

Place PC657-kernel.zip at the project root to regenerate the input. The verifier itself only needs the supplied Solution.lean, the upstream task verifier with its lean directory and the Physics Commons Lean 4.35.0 environment at /opt/lean-env. Run from the project root on a host supporting bubblewrap. Set VERIFIER to the path of the upstream PC-000657/tests/verifier directory.

```bash
python3 research/official_single.py
sha256sum official-submission/Solution.lean
mkdir -p .lake/official-pc657
env -u LEAN_CHECK_TIMEOUT TMPDIR="$PWD/.lake/official-pc657" python3 -I "$VERIFIER/check.py" "$PWD/official-submission"
```

The file has 1,846,186 bytes and SHA-256 `2ea9501d662fa93a007d10ac05911a2c33d537b456def1f4cef07a78fe2e84ac`. The following Git blob IDs match the saved PC-000657 task manifest.

| File | Git blob |
| --- | --- |
| check.py | 7928b1ac51e7527194fa9e9def7854f4eea2aa57 |
| lean/Challenge.lean | 6aa71a8945c4bc051128b1b6144b5d6e1bac0820 |
| lean/lean-toolchain | d87704efd3de81b2ecd0f3ba0a7f033001da5b36 |
| lean/lake-manifest.json | 7af55f0f4e620d768b6d25ebf14efb7f23862f01 |
| lean/lakefile.toml | 71e58cef20196b2c7a23c87310a70e072fb5c2e8 |

## Local run on 2026-12-18

The [raw result](check_output.json) reports a timeout at 1,800 seconds with zero accepted targets and no score. The checker reached the Solution build. Process samples put the start of Lean on Solution.lean about 26 minutes and 17 seconds into the run, leaving roughly 223 seconds. The preceding stages included building and exporting Challenge. These are observations on this machine with 3.8 GiB of RAM. A separate low-priority diagnostic ran during part of the Challenge build and may have affected timings. The JSON gives only the total time. It provides no verdict on whether the merged file compiles with sufficient resources. No submission was sent.

## Extended local run on 2026-12-18 and 2026-12-19

With the same input and verifier, setting LEAN_CHECK_TIMEOUT=43200 led to [another timeout](check_output_12h.json). The process was still compiling Solution.lean in the last observed sample, with substantial swap traffic. The checker returned no score. Neither run identifies the last accepted declaration in the merged file.
