# Reading forwarding definitions from an actual environment

The [earlier correspondence](COMPOSE.md) starts with a graph and
constructs a table. These proofs start with LeanPort records. They
separate three questions that have different answers in mixed
declaration streams.

## Three executable recognizers

| Input | Operation | Success certifies |
|---|---|---|
| Environment and length n | `StreamReadTable.scan env n` | The first visible bindings at numeric names 0 through n−1 have exactly the recovered bodies and backward references. |
| Whole environment | `StreamReadTable.inspect env` | The entire newest-first table has the prescribed order and syntax and is a valid graph. |
| Public requests and fuel | `StreamReadRequest.run f rs` | The requests have the forwarding grammar and `check_declarations f [] rs` accepts the returned environment. |

[StreamRead](StreamRead.v) recovers the arrow-tree shape and a word
of calls ending at the lambda-bound variable. All leaves paint the
same bottom proposition. Their numerical labels cannot be reconstructed,
so the reader chooses zero. Syntax checking includes the binder and
declaration metadata. [StreamReadTests](StreamReadTests.v) gives
a case where `expr_eqb` returns true on an implicit binder but the
reader rejects it. This matters when promising exact reconstructed
syntax. The reader handles the empty slice with a fixed default.

[StreamReadTable.mixed](StreamReadTable.v) proves both directions for
the visible slice. Extra declarations and shadowed entries can remain
in the environment. One test places a row referencing a missing name
between two valid bindings. The slice succeeds because it never
uses that row. Whole-table inspection fails. The order of two
same-named definitions also changes which word a slice returns.
These are observations about raw lookup. They do not admit those
examples as public declarations.

[StreamReadTable.complete](StreamReadTable.v) characterizes success
of whole-table inspection by existence of a representation in the
grammar together with certifiability. [StreamReadRequest.public](StreamReadRequest.v)
uses the original request order and includes the fuel threshold.
It is an equivalence restricted by a syntax predicate. A failed scan
does not imply that LeanPort rejects the declaration.

## What follows in a mixed environment

[StreamRun](StreamRun.v) uses successful recognition and a word
whose indices are inside the recovered slice. For any final expression
its forwarding simulation holds for every budget of rounds. For
a scoped local program with unvalued slots, every positive depth
fuel gives the same cost formula as in the pure table, evaluated in
the actual environment. Both reduction modes and public normal WHNF
are covered. Eventual success is precisely available rounds and
weak-head halting of the erased program. No global certification is
needed for these operational statements.

For declarative results [StreamEquation](StreamEquation.v) explicitly
requires `chunks env` and `certified env tr E` for the whole environment.
The visible bodies then supply the actual lookup at every step of
the counted delta/beta derivation. The induction builds the typed
argument under the lambda from the visible earlier declarations.
It cannot deduce visibility of a numeric name merely from well-formedness
in a larger environment. Unrelated names may also be well typed there.

[StreamTyped](StreamTyped.v) accepts a typed argument or a successful
public check, including checking the entire call. It proves eventual
success exactly when the forwarding cost fits. Each returned result
is a scoped local residual with declarative reduction and normality
for every pattern, a definitional equality to the call, and precise
rechecking and conversion fuel thresholds.

The numeric window is contiguous and begins at zero. Query indices
must stay inside it. All forwarding rows share a single arrow-tree
domain and the original exposed-definition convention. Arbitrary
interleaved rows are not certified by lookup. A next step is to
recognize a list of fresh selected names with a common domain and
transport the proof through a renaming, while excluding native
dispatch and proving freshness at each prefix. Test a permutation
that preserves final lookup but breaks historical admission.

Neither selector collapse nor universal typing follows from these
readers. Upstream correspondence and the full-port audits remain
open. `full_port_complete=false` and `proof_acceptance=false`.
