# Linux generated-source reconstruction

At continuation commit `385e64f150e4ddb0a415c9cd060a5988fcdbda72`,
1,128 source modules from the accepted5684 checkpoint were absent from `rocq/`
because they are generated. They are now reproduced under
`/workspace/.proof-native/linux-generated`, with every source SHA256 equal to
the immutable `checker-typed-name-string-projection-checkpoint.json` entry.
This establishes source identity only. No compiler, proof kernel or native
execution was run by this reconstruction, and no accepted count changes.

From the repository root, the reusable source-only command is:

```sh
python3 verification/cloud/recover_conagua_sources.py \
  --receipt /tmp/conagua-source-recovery-new.json
```

Choose a new receipt path on each run. The default output is the sibling
`.proof-native/linux-generated`; `--output` can select another directory.
Existing sources must match and are never overwritten. The helper retains
per-generator logs and staged sources, records command exits and hashes, then
rechecks all inputs and published outputs. A nonzero exit or an incomplete
receipt never grants source or proof acceptance.

The exact module-to-command mapping is in
`conagua-all-source-recovery-v2.json`, in each command's `outputs` map.
The recipe contains these generator families:

| Family | Source-only invocation, with `OUT` a staging directory |
| --- | --- |
| All artifact chunks and ABI text | `python3 verification/x64/embed_artifact.py OUT` |
| Original/inlined source data, 57 parts each, programs, physical table, compiler trees | `python3 verification/x64/embed_checker.py con-agua-hol-light/artifact/staged OUT` |
| All 1,819 compiled function comparisons, batched into 57 sources | `python3 verification/x64/compare_checker_code.py OUT --count 1819` |
| Program WF, entry and trampoline obligations | `python3 verification/x64/checker_obligations.py OUT` |
| Artifact/compiler linkage | `python3 verification/x64/link_checker_artifact.py OUT` after code comparison metadata |
| ABI setup and execution sources | `python3 verification/x64/abi_checker.py OUT` |
| Inlining index, 57 batches and complete program | `python3 verification/x64/inline_checker.py con-agua-hol-light/artifact/staged OUT` |
| Remaining exact source bindings and source semantics | Each checkpoint-pinned `verification/x64/*_checker.py`, except verifier/compiler/review drivers, with positional `OUT` |
| Legacy generator with a distinct filename | `python3 verification/x64/complete_driver_execution.py OUT` |

The executable helper selects the exact pinned generator set and verifies local
Python support inputs and artifact hashes before execution. Do not run the
`verify_checker*.py` drivers merely to regenerate source: they also compile or
kernel-check and depend on unavailable historical object stores.

The initial source-only pass ran 778 generators successfully and recovered
1,127 sources. It omitted the legacy-named `complete_driver_execution.py`.
Its incomplete receipt is preserved unchanged as
`conagua-all-source-recovery-v1.json`; the exact initial runner and separate
diagnosis are retained. The corrected pass ran all 779 generator commands,
reproduced all 1,128 expected hashes, and passed end-of-run input/output checks.

For the pending string-writer batch alone, the narrower tested recipe is
`recover_conagua_writer_sources.py`: it reproduces 129 source files using ten
generators. Its three target modules have a provisional 842-module source
dependency closure. Confirm actual build dependencies with the pinned
toolchain's `coqdep`; source regeneration does not validate compiled objects.
