# Observations during the recursive check

The [index](index.jsonl) records complete-line prefixes of the checker
log and the resource monitor, plus the immutable request and admission.
Each entry includes cumulative byte counts and SHA256 digests of the
uncompressed data. Concatenate the decompressed `new_chunk` files for a
given stream in index order. Unchanged streams have no new chunk.

The count of libraries started does not measure proof completion.
The snapshot is for inspection after an interruption. It cannot resume
the checker or replace the final log, command receipt or audit review.
All rows here have `recursive_kernel_checked=false` and
`full_port_complete=false`.
