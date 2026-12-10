# Narrow V4 retained-snapshot and V9 closure interface review

The reviewed draft adapter, updated prepared-view accessor, and shared closure
interface have no remaining blocking finding in this narrow source scope.
The complete V4 generated materializer was not available and is not cleared here.

The shared predicate and its three Python constants are AST-identical to the
four corresponding nodes in pinned V9 outer source c56b5ef1. The shared helper
accounts for the exact historical Python alias without changing either the
observed lexical dictionary or the canonical input map. An alias requires its
exact canonical target/hash, a separate canonical observation and canonical input
pin, and absence of the alias from input_refs. Other observed aliases are refused.
The existing exact gate-file exception is unchanged. This predicate accounts for
observations already present; it does not itself prove every required read occurred.

Adapter dd2a798a uses a new initially empty Snapshot.files dictionary independent
of Memory.files. Canonical and alias bind authenticate and rehash supplied bytes
without recording a snapshot read. Explicit read/file/json record the requested
lexical path; alias reads do not manufacture a canonical snapshot observation.
Memory's pins, buffers and input-observation domain stay canonical. Completed
lines iteration records only on normal exhaustion; partial close and UTF8 failure
do not produce a completed lexical observation. No physical filesystem behavior
is claimed by this retained-byte model.

The initial accessor e2e383d4 checked saved observation equality without requiring
a distinct copied dictionary. A fictional witness set the saved copy to the live
lexical dictionary and removed an ordinary observation; the initial accessor
accepted it. This was reported as a draft construction/interface obligation,
before final module generation or actual execution. Updated accessor 36747011
requires the saved copy to differ from both live maps and rejects that exact
witness. It also checks the exact Snapshot and memory objects, the anchored
observation-dictionary identity, unchanged completed observations, and explicit
canonical and alias entries. The old source is preserved with its original hash.

The 55 independent checks passed on their first execution: 20 successful cases
and 35 refusals. Dictionary-only fictional Snapshot fixtures exercise the exact
shared helper with fixed digest labels; those labels are not actual byte
observations. Separate true-buffer adapter fixtures explicitly substitute the
digest of fictional Python bytes in isolated namespaces. They never assert the
fictional bytes have the real interpreter digest. No actual binary, alias,
operational metadata, archive, process or resource state was read.

Final integration remains a separate review obligation: explicitly read canonical
Python before modeled imports, retain all unchanged predecessor and preparation
predicates, invoke the exact shared closure at the intended boundary, store the
same live Snapshot plus its object/dictionary anchors and dict(snapshot.files),
and retrieve that exact view for materialization without a fresh-empty fallback.
No prepare, materialize or gate execution occurred here. No broad V9 dispatch
review is claimed. execution_authorization=false and full_port_complete=false.
