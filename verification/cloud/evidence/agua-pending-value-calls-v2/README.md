# Recover concrete checker calls from the decoded queue

[The recorded theorem](../../../../rocq/AguaLPendingValueCalls.v)
recovers the successful check_value_group call and its execution
trace from each DecodedCall. It identifies the installed type and
body handles, the visibility, inference and sort checks, the special
level result and guards for theorems, and a nonzero definitional
equality answer. The check returns a single zero word. Relating the
intermediate values and states to the source checker is still required.

The [diagnostic build](diagnostics.json) compiled all 3,022 modules
and 35,263 direct imports. [Origin verification](check-origins.log)
hashed 37,059 files. [Archive verification](restore.json) matched
the restored files to the original build. The expanded kernel audit
is pending. `full_port_complete=false`.
