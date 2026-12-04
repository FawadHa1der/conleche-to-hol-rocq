# Native upstream tools and validation

The Rocq/HOL toolchain and `verify_all.sh` do not build the native upstream
checker or replay Lean. `full_port_complete` remains false. Native fixture
agreement is evidence about these executions, not a substitute for the open
compiler/ABI/ISA and source-correspondence proofs.

`python3 -I verification/cloud/install-native-tools.py` installs separate
checksum-pinned official Linux distributions under
`../.proof-native/native-tools/lean`. It does not modify the OCaml/Rocq prefix,
system packages, upstream sources, or global elan configuration. Archives are
verified against SHA256 values published in official GitHub release metadata;
every extracted file/link is compared with its verified archive on each run.
The installer records runtime versions and resolved dynamic libraries without
compiling anything.

| Checkout | Lean pin | Lean commit | Bundled Clang |
| --- | --- | --- | --- |
| standalone con-leche | `leanprover/lean4:v4.35.0` | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` | 23.1.0 |
| con-agua | `leanprover/lean4:nightly-2026-10-20` | `c260aee449e6bda694d253413ba713249803b4cb` | 23.1.3 |

ConAgua's Kraken dependency is exactly
`ba12834902fd19e837c97d0e5ea585d41348ee7e`; its own manifest has no dependencies.
Keep the committed manifest and use normal build resolution, not `lake update`.
The separately pinned con-ron/con-leche sources are already vendored as Lean
sources. Their original Rust/Lean binaries are not implied by that vendoring.

Source `verification/cloud/activate-native-tools.sh conagua` (or `conleche`) in
the command's shell. This puts the selected Lean/Lake ahead of the inherited
PATH, supplies a `cc` wrapper for the exact nightly's Clang23.1.3, limits Lean's
pool to one thread, and disables artifact-cache restoration. It does not change
the existing Rocq/HOL runtime. ConAgua's native and differential scripts either
use `CC` or hardcode `cc`; both resolve to the isolated wrapper. Main.c requires
C23 `#embed` (upstream documents GCC15+/Clang19+). The system GCC14.2 is too old;
the bundled compiler passed actual `#embed` compilation and byte-value execution.
Its compiler headers live at `include/clang`, so the wrapper passes that exact
verified directory explicitly with `-isystem`. The initial missing-header failure
and old wrapper are preserved. No separate Debian Clang download was needed.

Run compiler/kernel/native jobs under `verification/cloud/linux_job.py` with
the shared proof lock and the established memory reserve. `make -j1` is enough
for committed C/assembly; ConAgua Lean commands must use `scripts/lake` with
`LEAN_NUM_THREADS=1`. Plain `lake` bypasses upstream's source-stability and
artifact-cache safeguards. Never run native checks concurrently with a proof
job. The native artifact reserves about 6.25 TB of virtual address space with
`MAP_NORESERVE`; this is not resident RAM. Apply cgroup/RSS limits, not an
address-space ceiling that prevents the intended ABI layout.

The current actual result is recorded in `native-toolchain-ready-v1.json`:
both Lean versions elaborated a theorem and evaluated a closed expression,
the C23 embed check passed, and the committed native checker passed upstream
`make check`. All installed distribution bytes and the compiler wrapper were
checked before and after that run. The complete upstream Lean trees, generation
checks, differential suites, and formal correspondence remain pending.

The final frozen installer was tested against the downloaded/extracted trees.
Those downloads and extractions were performed and verified in the initial
staging pass; a second complete cold installation of the final reusable script
was not run. This distinction is preserved in the setup receipt.

Required execution layers, with separate success receipts:

1. Build the committed `main.c`, `checker.s`, `pins.bin`, and `reasons.h` using
   the pinned compiler; run upstream `make check` (accepted pinned prelude plus
   malformed input). A staging directory containing identical inputs preserves
   upstream source cleanliness. This needs no Lean build.
2. Run ConAgua `make regen-check`, which builds exact Lean generator imports,
   regenerates in temporary files, compares assembly/pins, and runs the pinned
   Kraken parser cross-check. Avoid `make regen`, which overwrites artifacts.
3. Run `python3 scripts/diff-e2e.py --parallel 1 --jobs 1` for native verdict
   fixtures. Its default helper resolves tests from con-agua's vendored
   con-leche pin `0d2f467bbe576f21e42ea861d246abef718f1c13`. A `--tests`
   override is not pin-validated; the standalone checkout is a different pin.
4. Build/test standalone con-leche with Lean4.35.0, and execute the port's
   `verification/fixtures/driver-label-readback.lean` in its actual environment.
5. Run appropriate ConAgua reference/interpreter differential layers after
   building `e2e-ref`, `e2e-l`, and `e2e-diff`. `scripts/e2e.py` is explicitly an
   upstream diagnostic, not a merge gate; its default eight jobs must be
   overridden with `--jobs 1`. Preserve fixture outcomes and all timeout/memory
   failures. These cannot close a universal correspondence obligation.

Rust/cargo and perf/valgrind are currently absent. A Rust con-ron executable at
vendored revision `97eead2d5b496f1017da5d11fe08bb1cb328eb7d` is required only for
claiming the con-ron comparison lane (`--refs`, or e2e without `--no-conron`).
Lean distributions also ship prebuilt con-ron/con-leche binaries, but those
binaries have not been tied to the project's source pins and must not be used
as the project references. `--no-perf` skips only performance counters; perf
benchmarks, extra Lean toolchain matrices, and the optional lean4lean/Mathlib
bridge are separate from initial native readiness. No external service is
required for the committed checker, generators, or local proof builds.

Fresh build checkouts, exact Kraken sources, and the correct vendored fixture
archive are staged separately under `../.proof-native/native-builds/v1`.
`native-full-workflow-plan-v1.json` records future commands; none has run.
The complete `tests/arena.sh` gate has additional prerequisites beyond a normal
Lean build: `pindump`/`natop-matrix` require elan and extra toolchains for a run
without skips, and selfcheck needs an exactly selected exporter and review of
its hardcoded eight-worker invocation. `native-extra-tools-plan-v1.json` records
exact prospective tool pins and the unresolved historical exporter/toolchain
patch-version mismatch. No extra toolchain archive has been downloaded.
