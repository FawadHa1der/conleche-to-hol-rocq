# V8 actual outer closure refuses the required Python alias

This is a source and fictional-filesystem finding. No actual Python executable
or alias was opened. No actual guard, outer launcher, preparation, gate, process
scan, compiler, archive decoder, or proof job was run for this review.

The retained metadata witness `dd900fec...` identifies the fixed lexical native
command input `/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3`.
Its canonical target is `python3.12`, and both have the fixed `fa674435...` hash.
That earlier witness authenticated the relevant native-plan/receipt metadata;
this review authenticates that retained witness without rereading actual payloads.

The unchanged V6 legacy loop retained in the V8 outer first calls
`snapshot.file(path, digest)` and then normalizes only the receipt comparison map
with `_, canonical = snapshot.bind(path)`. The real Snapshot implementation
records the lexical path in `snapshot.files`. `bind` records both lexical and
resolved paths and their ancestors in `snapshot.paths`, returning the lexical
and resolved Path objects. It does not remove or normalize `snapshot.files`.

V8 `preflight_v7` calls `predecessors` and then requires every lexical key in
`snapshot.files` to occur directly in `gate.input_refs`, except the gate file.
The required Python alias therefore fails this closure check. Adding that alias
to the gate map cannot repair the route: the unchanged recovery Inputs
constructor allows only the fixed canonical Python path outside the workspace
domains and rejects the alias before reading any file.

The preserved witness executes the exact original legacy normalization loop and
following receipt/policy comparison on a temporary fictional file and symlink,
using the unchanged real Snapshot class. That comparison passes and Snapshot
retains the lexical key. The exact actual outer closure loop then refuses the
canonical-only map. An explicitly forbidden alias-map positive control passes
only the isolated closure. Separate unread Inputs constructors accept the real
canonical path descriptor and reject the real alias descriptor. No production
validator was modified or substituted in those source predicates.

The V8 guard's recovery route compiles the hash-checked Snapshot helper into its
module and hands the unchanged outer a checked frame. It does not substitute a
canonicalizing Snapshot implementation. The guard itself has no corresponding
Snapshot.files closure or predecessor replay before handing off to the outer.

## Required repair scope

Keep canonical input maps, original native metadata, recipe requirements, actual
Snapshot observations, raw hashes, and final Snapshot.finish checks unchanged.
Only the known fixed Python alias may receive special closure accounting, after
checking its fixed hash, real bound resolution and matching canonical input pin.
Unknown aliases must not receive a general normalization exception. The lexical
physical observation must remain present so finish rechecks it and its target.

An additive actual outer successor must be selected by an additive guard and
plan/review set because the current guard pins the old outer and plan exactly.
The pure materializer's fixed SOURCES selection also requires a reviewed
successor. Its gate-validation path should exercise the same closure predicate
as the actual outer so this compatibility obligation is no longer omitted.

Changing the reviewed source selection requires a new binding timestamp at or
after its source clearance. That timestamp participates in the generated
history. Existing V8 history and preparation outputs are exclusive and must not
be overwritten. Any successor capture therefore needs its own selected output
generation, complete physical passes, actual terminal and root acceptance.
The final absence collector's fixed prepared/history paths, independent review
driver and gate-writer templates must select that successor generation before
they are frozen or used. No new scan or gate exists to preserve at this point.

The successful preparation77953 remains valid evidence of the exact selected
V3 pure preparation and both complete physical read passes. It is not evidence
that the incompatible actual V8 outer can dispatch a compiler. No mathematical
counter, proof acceptance, resource limit, 120-second gate freshness predicate,
canonical input rule, or shared serial-lock requirement changes with this finding.

All frozen V8 sources and prior positive/negative reviews remain unchanged.
`full_port_complete=false`.
