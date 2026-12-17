# Numeric return on the mapped checker image

All 1,881 modules in this six-root diagnostic compiled. The [comparison](comparison.json)
binds two proof-only edits to the [prior attempt](../x64-reply-trace-v3/README.md)
and its [original sources](initial/). Specifying the contradictory equality
in compare_returns reduced a 45-second timeout to 3.629 seconds. Transport
of the second-phase result over abstract layout and result equalities
replaced an expensive rewrite. X64SeqReturn compiled in 1.673 seconds,
with sampled peak group RSS 843,833,344 bytes. Its earlier attempt reached
4,297,027,584 bytes and stopped.

The [archive comparison](verify.json) covers 1,867 reused compiles
and 14 new compiles. After the [origin check](check-origins.log),
[review.py](review.py) checked the driver, plan, actual source hashes
and the exact ordered report using two verifiers. The [report](review.json)
has all 406 names from 47 sources closed under the global context.
Rerun with the pinned Python and `-B` at this revision.

X64ReaderMapped.reader_return starts with an ABI call, the capacity and
length bounds, matching pin prefix, bias bounds and mapped, separated
checker text. It keeps the concrete flag stream, intermediate traversal
and machine return, including the marked second phase. The agreement
proof keeps the resource and error cases. Equality of the return counts,
states and residual streams in EndsAt uses an initially unmapped target.

This result still needs the full worker selection and recursive kernel
check. It does not close the auditor or upstream source correspondences.
`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
