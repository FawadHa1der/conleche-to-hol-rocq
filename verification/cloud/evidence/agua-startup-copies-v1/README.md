# Reversible cache for duplicate startup objects

Use [the cache tool](../../rocq_startup_copies.py) only with closed builds and
no running proof jobs. It is specific to the eleven failed startup retries.
It checks each retry against its pinned archive and validates the object
hashes. It excludes every newly compiled object, every direct input or
output of every command (including failed commands), the successful
twelfth build and all audit directories.

Run `python3 -B verification/cloud/rocq_startup_copies.py save` to write
compressed, deduplicated copies under the native recovery directory.
Save writes no build directory. Keep the reported index digest. For each
subsequent command replace `save` with the action and
`--index-sha256 DIGEST`. Use the same `--generation N` throughout if
starting a fresh cache after an interrupted save.

* `check` verifies the index against the receipt exclusions, the complete
  compressed contents and the surviving originals.
* `compact` runs a full preflight and repeats verification before removing
  redundant copies. Only the listed copies become cache-resident. The
  working origin for future builds is the complete twelfth attempt.
* `restore` reconstitutes missing files with the original bytes, modes and
  nanosecond modification times. It refuses to overwrite a changed file.
  Run it before any historical check of the eleven intermediate directories
  or their direct copy paths. A partial update can be recovered with this
  command, including an interrupted directory timestamp update.

The [117 tests](tests.log) include interrupted writes, damaged cached
objects, link rejection, protected inputs and repeated restoration. No
compilation or kernel check is performed by this tool.
`full_port_complete=false`.

On this Cloud instance the [save](save.log) and the two passes of
[compaction](compact.log) matched 36,201 eligible copies, 3,809 distinct
objects and 2,450,899,877 uncompressed bytes. The local recovery store
occupies 149 MiB. Free disk increased from 1.9 GiB after saving to
4.2 GiB after compaction. The [compressed index](index.json.gz) matches
the live cache index. The original source and evidence archives remain
available for independent recovery on a new instance.

To restore the copies on this instance run

```sh
python3 -B verification/cloud/rocq_startup_copies.py restore --index-sha256 f418d98ebeeafe039f2153a6b59e0b1eb29014e394c4cde5cd97459eb37d6378
```

The live cache passed the complete preflight and post-compaction object
inventory checks. The restore command has only been run on test fixtures.
