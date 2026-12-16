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

Run `python3 -B check.py` here to verify the archived chunks, cumulative
digests, process identity, resource summaries and library counts offline.
To also compare every byte with the original attempt, add
`--attempt /workspace/.proof-native/agua-linked-audit-v1/evidence/20261216T080811-5b781f4a95ce4f05bfeae3ac0bb30c76`.
