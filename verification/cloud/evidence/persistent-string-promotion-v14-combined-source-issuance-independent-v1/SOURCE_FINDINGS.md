# Preserved source findings before invocation

`review.draft01.py` was never invoked. Independent static review and bounded actual-schema inspection found that the sealed map audit stores the five offline repair descriptors in a dictionary with named roles, not a list. Draft02 preserves draft01 and checks the exact five-role dictionary before iterating its values.

The independent reviewer also identified that a pre-stat size check followed by `Path.read_bytes()` did not itself bound a raced read. Draft02 uses a bounded `read(16 MiB + 1)`, checks the opened regular file's size and link count, and rejects excess length. This finite source reader grants no runtime current-identity authority.

Draft02 additionally binds the actual immutable root issuance generation `a88af820...` and complete original tool envelope `ddb18485...`, supplied after draft01 was authored. It checks their actual closed schemas, exact original three-field arguments (no inferred yield setting), terminal chunk995d40/exit0, canonical file and held/inventory joins, source-only flags, and recorded metadata counts. It does not repeat the root's 52-file scan or invoke `issue.py`.

No actual audit report was produced from draft01; the pending report template remains unchanged as historical evidence of the pre-observation stage. No canonical source/control file was modified.
