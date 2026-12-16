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
