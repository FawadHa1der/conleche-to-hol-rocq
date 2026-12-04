# Exact-source Linux cap exception

`rocq_extend_partial_v2.py` preserves the verified partial-origin workflow from
frozen `rocq_extend_partial.py` (e6541f84…), with a separately named entrypoint and
v2 identity/result schemas. Frozen e654, d68 full-extension, 5172 partial-audit,
b640 fresh driver, dependency scanner, and Linux runner bytes are unchanged.

Only `AguaLFrontStringCoreGrowth` with source SHA256
`474f628bb1ce52b8516d00ce180870f6f5ab426a4c2ed649797dddaf16d6e20a`
receives a 512 MiB RSS cap and 45-second timeout. The same module at any other
well-formed source hash retains 384 MiB/45 seconds. All other six pending
push/writer modules retain 384 MiB/45 seconds, including if supplied the exception
hash under another module name. No proof source or statement changes here.

The profile preserves the actual prior invocation: ordinary compiles 4 GiB/300
seconds; recursive kernel 4 GiB/3600 seconds; dependencies 1 GiB/120 seconds;
reserve 7 GiB; sampling interval 0.1 seconds. CLI profile values must match these
exact values. Linux headroom admission/live checks and own-job kill semantics
remain in the unchanged frozen runner. Historical Mac thresholds are not used.

The exact exception and complete profile are recorded in request, identity, and
terminal result. The identity hashes the request; both are explicit inputs to
every new command and are checked before/after execution. New compile markers
also record their expected resource policy. Dispatch checks the returned policy;
final replay independently derives each compiler policy from module/source SHA
and checks its raw receipt and marker. Dependency and recursive kernel policies
are likewise checked. An internally consistent altered request/receipt cannot
legitimize a broader cap, longer timeout, lower reserve, or changed sampling.

All old original compiler/partial-copy/kernel provenance, source/dependency and
toolchain revalidation, own authoritative dependency checks, transitive source
invalidation, and mandatory whole-target recursive kernel audit remain. Only the
strict passed partial certificate is a permitted origin. No resume or extension
of extension is supported. Both acceptance flags remain false.

The failed prior attempt is preserved byte-for-byte under
`evidence/push-writer-repair-v2-resource-stop-v1/actual-stopped-build.tar.gz`, with
all-file hashes and actual receipt facts in `archive-review.json`. Its first new
compile was stopped at 384 MiB, with sampled peak 413802496 bytes, elapsed 1.882
seconds, and empty compiler output. It had 583 reuse markers, zero newly passed
compiles, and no final kernel. This does not establish that 512 MiB is sufficient.

Use the same reviewed 879-source plan/pin map and partial certificate as the
stopped attempt, a fresh build directory, and this new entrypoint only after
independent source review and coordinator assignment of the serial job slot.
The synthetic suite `test_rocq_extend_partial_v2.py` runs with fake objects/tools,
mocked runner calls, and real process/lock operations forbidden. Tests are not
proof execution evidence. Source/correspondence acceptance remains separate.
