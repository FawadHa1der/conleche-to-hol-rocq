# Loaded checker execution and phase observations

The [plan](plan.json) has 1,333 modules, 18,311 imports and a single
target, AguaLELFChecker. It retains every source and import from the
[previous plan](../agua-loaded-elf-driver-v3/README.md) except for that
target. Four added modules cover mode dispatch, the source call, phase
observations and the final heap relation. The byte-list ABI layout, load
bias, space condition, caller's return address and arbitrary choice streams
are unchanged.

The new statements retain the same bounded numerical execution and
CheckerReturn witness. On success, the final machine memory must represent
the heap returned by the last staged phase. The other branches retain
resource exit and the exact non-fuel error code. A return from the staged
program still needs a separate refinement to the high-level checker and
the upstream runtime. This plan makes no claim about an actual Linux
loader or hardware.

## Input reconstruction

No compiler outputs from the previous machine's interrupted v3 attempt
were available here. After [cold recovery](../linux-cold-rebuild-v1/README.md),
all 779 pinned generators completed and recovered all 1,128 expected
source digests. The byte generator prepared 46 groups covering 453 chunks,
and the linked segment generator used the 1,132,694 text bytes. All 1,329
source digests in the v3 plan matched before extending the target. See
[reconstruction](generation.log), [generator receipts](generation.json),
[groups](groups.json) and [segments](segments.json).

```sh
base=/workspace/.proof-native
python3 -B verification/cloud/recover_conagua_sources.py --receipt "$base/recovery/conagua-generated.json"
python3 -B verification/cloud/checker_byte_groups.py --output "$base/checker-byte-groups-v1"
python3 -B verification/cloud/checker_link_segments.py --output "$base/checker-link-segments-v3"
```

Use fresh output paths for source generation. The four original generated
snapshots take precedence over the byte-identical regenerated copies.
The [launch](launch-tool-return.json) uses the [integrated profile](../../AGUA_ELF_AUDIT.md)
in compile-only mode. The built-in dependency ordering and adjacency checks
preceded compilation.

## Completed compiler batches

The archive names use one-based inclusive positions in the actual coqdep
order. The first archive also holds all selected sources, build controls,
dependency reports and initial probes. Each batch includes the completed
markers and objects, plus the corresponding new compiler receipts, outputs
and logs. Files were checked after archiving. The original compiler
origins remain necessary for rechecking copied modules.

These are partial compiler records. A complete build, recursive audit
and correspondence review remain open. `full_port_complete=false`.

Through [position 1,167](through-1167.log), 472 modules compiled and 695
matched authenticated Linux origins. See the [first](compiled-0001-0900.json)
and [second](compiled-0901-1167.json) archive manifests. The complete
[generator logs](generator-logs.tar.gz) are independent of the compiler
batches. The original driver was still running at this checkpoint.

Through [position 1,200](through-1200.log), 504 modules compiled and
696 matched earlier Linux compiles. The [third archive](compiled-1168-1200.json)
ends at AguaCheckerCodeBatch021. The [recovery trial](../origin-continuation-v1/README.md)
checked the archived prefix in the order reported by coqdep.

## Image and runner tests

The [fixture run](fixture-tests.log) skipped one executable comparison.
Decompressing [the archived checker](../native-toolchain-v1/validation-v2/upstream-checker.gz)
gave 2,711,704 bytes with SHA-256
`1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6`.
Both the archived manifest and the pinned comparison script give that
digest. The checker file served as data. The [layout run](full-layout-tests.log)
passed all 36 tests. The [wider suite](all-image-tests.log) then passed
132 tests including those 36. Neither run skipped a test. With the files
from input reconstruction in place, run from `verification/cloud`.

```sh
base=/workspace/.proof-native
export X64_CHECKER_ELF="$base/recovery/archived-checker-v2.elf"
export X64_CHECKER_GROUPS="$base/checker-byte-groups-v1"
export X64_CHECKER_LAYOUT="$base/x64-whole-layout-v1"
python3 -B -m unittest -v test_rocq_incremental.py test_checker_*.py test_x64_*.py
```

The [fourth archive](compiled-1201-1235.json) contains the next 35 new
compiles. Through [module 1,235](through-1235.log), all 57 code batches
compiled. This brings the count to 539 new and 696 reused. Later checks
include combining the code, checking the inlining transformation, and
joining the linked image to the sequential driver. The separate
[pending dispatch plan](../agua-pending-dispatch-v1/README.md) builds
on that result.

The [fifth archive](compiled-1236-1270.json) includes the global program,
artifact and ABI links, mode and sequential links, inline index and
first 23 inlining batches. Through [module 1,270](through-1270.log)
574 modules compiled and 696 matched earlier receipts. The [extended
dispatch plan](../agua-pending-checks-v1/README.md) strengthens the
counter bound and tracks individual pending calls.

The [sixth archive](compiled-1271-1304.json) reaches
[position 1,304](through-1304.log) with 608 new compiles and 696 reused.
It covers inlining batches 023 through 055 and the structural identity
proof for unchanged leaves. The [record plan](../agua-pending-pool-v1/README.md)
and [installation plan](../agua-elf-installation-v1/README.md) use the same
ELF sources. Their extra proofs are pending.

## Stop in the source verdict proof

The [seventh archive](compiled-1305-1323.json) includes inlining
batch 056 and the whole inlining round, compiler link, loaded driver,
image and driver outcome. [Compiler review](closure-review.log) covers
627 new and 696 reused results, including 1,819 function inlining
equations. The [driver](driver.log) stopped on AguaLDriverObservation
after 300.17 seconds at 3,285,405,696 bytes of sampled peak group RSS.
This was the wall time limit. No marker was issued for that module.
The following nine modules were never reached. The [final archive](completion.tar.gz)
contains the result, unsuccessful command, memory samples and partial
files. See the [process return](terminal-tool-return.json).

[Origin verification](check-origins.log) authenticated 14,072 files
with 1,323 successful modules. [Temporary reconstruction](restore-dry.log)
checked 24,740 files, including all seven batches and the original
compile dependencies. These checks neither ran a kernel audit nor
upgraded any result to proof acceptance.

A [timed diagnostic](time-trial.tar.gz) used the exact original module
and the 1,323 compiler objects above. Its last completed command was
`intros [Active Accepted]` at byte offsets 3660–3685. The next command
was `apply source_acceptance_result in Accepted as (vs & m & Run & Head)`.
No subsequent command finished within 120 seconds. The result preceded
both trailing assumption queries. [Trial 1](elf-observation-time-v1.log)
failed to import the local Python helper before any compiler invocation.
[Trial 2](elf-observation-time-v2.log) used the repository helper path.
The [revision](../agua-loaded-elf-driver-v5/README.md) replaces just
the timed tactic with the fully instantiated forward direction.
