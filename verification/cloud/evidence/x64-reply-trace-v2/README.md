# Numeric call to the second phase

The [comparison](comparison.json) checks one proof edit against the
[first diagnostic](../x64-reply-trace-v1/README.md). The earlier
[source](initial/) and [two](../x64-reply-route-focus-v1/README.md)
[focused attempts](../x64-reply-route-focus-v2/README.md) remain.
The register move and the physical call are proved over arbitrary
machines and instantiated at the exact intermediate states.

X64ReplyRoute compiled in 2.952 seconds. X64SeqHost and X64SeqNumeric
compiled in 1.302 and 2.650 seconds. X64ReplyDone hit the 45-second
diagnostic cap in the PUSH proof. The [archive](verify.json) and
[origin review](check-origins.log) cover 1,866 successful compiles,
one failure and 14 blocked modules. The compiler simulation still
requires its entry and resource assumptions. No recursive audit yet.

`proof_acceptance=false`, `full_port_complete=false`.
