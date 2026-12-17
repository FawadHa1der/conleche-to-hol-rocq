# Recover superseded worker and store copies

The [manifest](../../retry-manifests/6f60399a0c8e05381e6db681c5cb67159ae4d16874b2ace0971af1bee47462ea.json)
selects worker rules v1–4 and store prefix v1–3. The [archive check](review.py)
and [size ledger](verified.json) cover 29,362 duplicate objects and 6,563
distinct digests. No selected path overlaps the archived compiler commands,
focused checks or current selections. The current incremental driver adds
a joint audit profile. The historical driver is pinned separately to the
version in each archive. Both [storage tests](tool-tests.log) and
[index tests](index-tests.log) use synthetic fixtures.

Retain all originals, direct command inputs and outputs, records,
archives and complete successor builds. Restore the entire group before
reproducing a historic working-tree snapshot, using a selected origin
directly, or archiving one again. This operation grants no proof credit.
`full_port_complete=false`.
