# Join ordered source rows to the sequential x64 tail

The [checker result](../../../../rocq/AguaLELFLinkedQueue.v) uses the
frontend handoff to derive the ordering witness, then connects the
unique typed queue and source records to the observed phase B calls.
[The tail statement](../../../../rocq/AguaLELFQueuedRows.v) uses that
same handoff, queue, memory witness and accepting print arguments.
The separate worker result still assumes the subcall simulations.

[The plan](delta.json) uses the [request rows base](../agua-elf-request-rows-v1/plan.json).
It selects 39 targets with 5,511 modules and 70,202 direct imports.
[Receipt selection](forecast.json) found 3,205 exact reuses and
2,306 new compiles, including 2,298 shared dependencies. The
[launch](launch-tool-return.json) requests a compiler diagnostic.
Its result must be reviewed separately. No new kernel audit is claimed.
`full_port_complete=false`.

The first [recovery batch](compiled-0001-2750.json) covers entries
1–2,750 of the confirmed coqdep order. It contains 102 new compiles
and 2,648 reused objects. The [batch tool](../agua-loaded-elf-driver-v4/archive_finished.py)
checks each completed marker and receipt, compares every archived
member hash and rechecks the inputs. Subsequent batches use disjoint
inclusive ranges. The live files of unfinished commands are excluded.

The first archive exceeds the GitHub per-file limit. Reassemble the
three parts in numeric order in a separate working directory. The
resulting SHA-256 must match the original batch manifest. From the
checkout root, with a fresh destination, use the following commands.

```sh
d=verification/cloud/evidence/agua-elf-linked-queue-v2
f="$d/compiled-0001-2750.tar.gz"
sha256sum -c "$f.parts.sha256"
out=$(mktemp -d)
cat "$f".part-??? > "$out/compiled-0001-2750.tar.gz"
sha256sum "$out/compiled-0001-2750.tar.gz"
```

### Automatic splitting and restore check

Run `python3 -B verification/cloud/rocq_save_batch.py BUILD START END DESTINATION`
from the repo root for a completed range. The command saves small archives
whole and divides larger ones into pieces of at most 40,000,000 bytes.
All pieces are read back and checked against the complete archive
digest before the metadata is published.

Run `python3 -B verification/cloud/evidence/agua-elf-linked-queue-v2/check_prefix.py`
to check the saved prefix. The restore reads split archives directly.
The [first two batches](restore-2930.log) restored all 2,930 modules
in the authenticated order. The check verifies the source and object
digests and the dependent object pins. It runs no proof process.
The [92 tests](batch-tests.log) include missing, reordered and mixed
parts and protect the existing coqdep pins.

The [third batch](compiled-2931-3100.json) adds 168 fresh compiles
and two reuses. The [restore](restore-3100.log) checked all 3,100
records through AguaLInputPhysicalReadback.

The first automatically saved [batch](compiled-3101-3250.json) was
included in the [3,250-module restore](restore-3250.log). To continue
saving a live build, use the following command once the coqdep and
driver files exist and previous batches have been checked.

```sh
name=agua-elf-linked-queue-v2
python3 -B -u verification/cloud/rocq_save_batch.py \
  "/workspace/.proof-native/$name" "verification/cloud/evidence/$name" --follow 150
```

The writer reads complete progress lines in coqdep order and checks
the receipts before saving a new batch. It never starts Rocq or pushes
files. It stops at the first failure or gap and can save a short final
batch. A successful checkpoint does not imply successful compilation
of the remaining targets. See the [99 tests](follow-tests.log).

The [next 150 entries](compiled-3251-3400.json) include 125 fresh
compiles and 25 reuses. [Restore verification](restore-3400.log)
now reaches module 3,400.

The [3,550](restore-3550.log) and [3,700](restore-3700.log) checks
include 268 new compiles and 32 reuses across the two batches.
The last module in the second batch is AguaLArenaPackedExprKeyView.

## Recovering the compiler receipts

From the repository root on a fresh Linux checkout, run

```sh
python3 -B verification/cloud/restore_rocq_origins.py agua --linked
```

This includes the Agua continuation, 17 more archived builds, three
historical worker directories and all consecutive published batches.
The [initial clean trial](linked-trial-v1.log) checked 90,940 files for
the first 3,400 entries and their contributing origins. The
[catalog](../../queue_origin_archives.json) pins both the complete
archives and the compact diagnostics. Only the listed compiler origins
are usable. Additional directories can be partial.

Add `--restore` to install the reconstruction at the original paths.
The three shared directories can also be installed by the separate
`main --continuation --restore` command. Every required file in an
existing shared directory must match before any new directory moves.
All other destinations must be absent. Run the printed
`rocq_incremental.py --check-origins` command separately with the
pinned toolchain. See the [initial tests](linked-restore-tests.log)
and [119 tests with shared inputs](linked-restore-tests-v2.log).

The [combined trial](trial_shared.py) exercised Main and Agua in sequence
with private destinations. The [log](trial-shared.log) records 21,747
and 93,426 file checks respectively and three matching pre-existing
directories. The trial used 3,700 linked entries. It did not modify
the original builds. The [3,850-module check](restore-3850.log) adds
150 fresh compiles through AguaLArenaLiteralKindFindCall.

## Terminal evidence

Wait for both the compiler and checkpoint writer to exit. The
[terminal archive tool](../../rocq_terminal.py) fills gaps between the
batches and the final build. It checks each batch against its digest,
build identity, coqdep order, module markers and objects. It stores
the missing non-object evidence and directory entries only. A normal
save also validates command receipts and diagnostic accounting.
The [134 tests](terminal-tests.log) include source failures, blocked
modules, a resource stop, split archives and interrupted publication.

```sh
name=agua-elf-linked-queue-v2
build="/workspace/.proof-native/$name"
out="verification/cloud/evidence/$name"
tool=verification/cloud/rocq_terminal.py
python3 -B "$tool" save "$build" "$out"
```

Use the returned `manifest_sha256` as `pin`. Retain it independently.
Restore to a new, private staging directory. This also checks every
non-object file against the original and reads back the restored copy.

```sh
stage=$(mktemp -d)
python3 -B "$tool" restore "$out" --sha256 "$pin" --into "$stage" --compare "$build"
```

A nonzero `unbatched_markers` count requires separate preservation of
the remaining objects for reuse. Restore the ordinary compiler origins
separately. This comparison covers contents, relative paths and modes.
It excludes timestamps and ownership. A missing result cannot be
published. Only use `--preserve-failure` to retain a failed result outside
normal diagnostic accounting. That option makes no accounting claim.
Neither operation confers proof credit.

## Terminal result

The [compiler driver](driver.log) recorded 2,303 successful fresh
compiles, 3,205 reuses, one source error and two blocked dependents.
AguaLPendingFrontend could not rewrite the marker through a heap
projection. AguaLELFLinkedQueue and AguaLELFQueuedRows consequently
did not compile. [Dependency review](diagnostics.json) and the
[origin check](check-origins.log) verified all 5,508 successful
entries, including 60,026 original files. No recursive check ran.

[The final contiguous batch](restore-5313.log) ends before the
failed module. All 195 later successful markers were reuses from
agua-pending-worker-v2. Their object bytes are available from the
matching worker inputs. [The terminal supplement](save-terminal.json)
added only 204 files. [The independent comparison](restore-terminal.json)
matched 29,491 retained files and 191,949,981 bytes, including the
compiler failure. The [manifest](terminal.json) SHA256 is
`5765ca63176375a386af0bfe6c76252ee3940060857fa2433f8bd81e2d7aad6b`.

[The timing summary](report-timing.json) for successful fresh compiles
found 2,697 assumption reports totalling 3,609.208 seconds out of
6,337.664 seconds of command time. Multiple queries in 359 files
accounted for 1,280.041 seconds. Grouping those queries would still
require checking the union of their dependencies. These numbers
measure time spent and do not predict the savings.

[The next plan](../agua-elf-linked-queue-v3/README.md) changes only
the frontend proof. `full_port_complete=false`.

The [post-failure recovery trial](linked-trial-terminal.log) located
all 5,508 sets of compiler inputs in a private reconstruction. It
checked 105,592 files across the supporting histories. The 195
reuses beyond the prefix match their original worker marker, compiler
receipt, source, object and dependency pins.
