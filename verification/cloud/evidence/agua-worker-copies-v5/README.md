# Recovery of working objects from the slice and cursor trials

This [manifest](../../retry-manifests/59fa1779310195d2d6dada3fb176c8037b17af062cb2b692c57650f81b502653.json)
identifies two stopped worker integrations and three earlier reader
trials. The [index](index.json.gz) and [verified readback](verified.log)
cover 12,256 reused copies, 1,098,677,629 bytes total. The local
[store](store.log) holds 3,994 distinct compressed objects. No
command input or original output is retired, including the
successful slice proof from the stopped integration. No current
compiler origin or kernel build is affected.

Restore the five working directories before using them directly.

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore \
  --manifest-sha256 59fa1779310195d2d6dada3fb176c8037b17af062cb2b692c57650f81b502653 \
  --index-sha256 85ec25540d1a9605885a27b4dc8b101054a2044284a560635d646fd8b6dad95e
```

Storage only. `proof_acceptance=false`, `full_port_complete=false`.

The [completed compaction](compact-launch.json) retired exactly
the 12,256 verified duplicate copies. The [free space](space-after.log)
measurement was 8,503,377,920 bytes.
