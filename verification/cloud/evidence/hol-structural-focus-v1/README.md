# Projection reduction diagnosis

[Trial a](review-a.json) compiled the selected sources, then failed
in the declaration SOURCE_INDEXED_PROJ_CERT after 403 trace events.
HOL reported a malformed match expression. The case arrow and negation
in the constructor branch were written as a single symbolic token.
The active staging separates them by one space, and checks the
independently derived observer quotation. It records the insertion
and verifies the byte-for-byte inverse. The historical sources are
unchanged. [51 static tests](extension-tests.log) passed, including
rejection of a missing negation and of altered token locations.
The [dry run](preflight.json) retains all 320 exports and 154
declarations. No new proof has been registered.

[Trial archive](trial-a.tar.gz) and [digest](trial-a.tar.gz.sha256)
include both command receipts and the original focused selector.
Restore in `/workspace/.proof-native/hol-beyond-110` with the tracked
extension from `aea2aa2fb5bc2c85732a17e38fa2309299807a06`.
Run [review-a.py](review-a.py) with those inputs. It compared
1,658 distinct files, commands, evidence hashes and the trace prefix.
`full_port_complete=false`.

## Trial b

[The rerun](review-b.json) parsed the corrected certificate and passed
both SOURCE_INDEXED_PROJ_CERT_EQ and SOURCE_INDEXED_PROJECTION_SELECT_EQ.
It failed at SOURCE_CACHED_PROJ_LITERAL_SIMULATION after 409 trace
events with a tactic list length mismatch. The [archive](trial-b.tar.gz)
includes the new selector. [Review](review-b.py) verified both receipts.
Restore as for trial a with the extension from
`4c3b030eaa09778916661668ab3f62875e810cd1`.
`full_port_complete=false`.

## Trial c

[The candidate](trial-c.tar.gz) splits both literal cases before
introducing the hypotheses. It uses branch witnesses in the projection
and output frame proofs. The two successful guard proofs are unchanged.
[The review](review-c.json) matched all 413 trace events, six selected
exports, both command receipts and 1,660 distinct files. Runtime was
21.05 seconds. The diagnostic is separate from the registered prefix,
which ends at row 110. Use the extension revision specified for trial b.
`full_port_complete=false`.

## Combined replay staging

The [four changes](../../hol_projection_tactics.py) reverse to the
historical tactics. The fully spaced source matches both successful
receipt inputs for trial c. The [52 tests](candidate-tests.log) check
all six exports in order, the complete trace and the original
quotations. The [preflight](candidate-preflight.json) preserves the
56 rows, 320 exports, 154 declaration bindings and six witnesses.
Repeat trial c's receipt inspection with commit
`acf99a24fdfdfedfaa9c8f93fc5aeda35b080605` and the original inputs.
`full_port_complete=false`.
