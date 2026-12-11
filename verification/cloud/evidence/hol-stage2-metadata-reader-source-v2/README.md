# G04 metadata reader V2: operational source candidate

This additive packet preserves sealed V1 and supplies the previously missing
six-argument ingress, exact context and source-review validation, compressed-CMI
child bridge, provider join and complete stdout path. It has not read installed
toolchain/proof/native artifacts, started an actual child, compiled/evaluated
OCaml, inspected a process/resource record or acquired the proof lock. All
actual anchors are null. Source implementation and synthetic tests are not
G04 acceptance; execution, activation, proof acceptance and full completion
remain false.

The immutable source review snapshots retain both iterations. Snapshot1 was
reviewed and exposed two collection gaps. Snapshot2 retains child stdout,
stderr and actual return status across every post-child validation failure,
including malformed JSON, a missing import CRC, changed raw bytes and later
artifact guards. It also owns child cleanup if selector construction fails.
The helper source is unchanged across these snapshots.

## Exact ordinary command and initial context

The outer command remains exactly
`[python, -I, -B, reader_source, --catalog, metadata_catalog]`. The unchanged
ordinary runner owns the30-second deadline,1GiB sampled whole-group RSS cap,
7GiB reserve, shared proof lock and complete command.log/request/receipt
collection. The metadata reader writes no declared output files; complete
canonical metadata is stdout. No extra ordinary job is introduced.

The source derives one fixed context path: `metadata-context.json` beside the
actual invoked reader source. Catalog, source, context and review ingress use
the retained reviewed observer's anchored no-follow descriptor machinery.
The reader checks source/review bytes and all nine exact review fields before
starting a child. It rejects duplicate JSON keys, nonfinite numbers, aliases
for these ingress files, wrong paths, incomplete origin maps, changed auxiliary
pins, unknown admitted interface/code/source files and changed memberships.
Ordinary artifact aliases retain their full descriptor/identity observations;
they are not silently canonicalized out of the catalog.

Context has exactly these fields:

- `schema = hol_stage2_metadata_context_v2`;
- `reader_source_member`, `reader_source_path`, `reader_source_sha256`;
- `reader_review = {path, sha256}`;
- `auxiliary_inputs`, mapping every selected initial helper/source/native input
  path to `{sha256, kind}`;
- `origins`, mapping every catalog member to its actual artifact-origin class;
- `cwd`, `stdlib`;
- `helper = {runtime, toplevel, archive, source, include_directory, environment}`.

The context and late metadata catalog cannot occur in their own auxiliary hash
map. The external ordinary input chain binds the context's actual hash. The
review record binds source bytes, and the context pins that separate review;
the source does not embed its own review hash. Context therefore introduces
no source/review/context digest cycle.

The additive binder must join the context to actual artifact members, source
pins and initial inputs from before compile1, and join its origins to the
actual artifact-origin map. The reader's context assertions alone cannot prove
that an input was present in a previous command's receipt. The binder successor
also selects the exact existing toolchain roles: `prefix/bin/ocamlrun` as ELF,
`prefix/bin/ocaml` as toolchain_file, `stdlib/compiler-libs/ocamlcommon.cma` as
CMA and its parent as include directory, plus the exact reviewed ML helper.
These are additional binding checks, not permission to execute this packet.

## One bounded child inside metadata job38

The child argv is constructed exactly as
`[runtime, toplevel, -noinit, -noprompt, -I, include_directory, archive, helper]`.
Every selected code/source/native path is pinned before the call. It receives
an explicit complete environment equal to the baseline link's isolated
environment, with no inherited variables or loader-injection additions.
Complete actual admitted linker/helper search directories are captured before
execution and checked again afterward.

The toplevel evaluates the source helper inside metadata job38. This avoids an
unreported40th compile job. It does not run HOL. It inherits the ordinary job's
process group; the wrapper creates no session or group. The child has a
stricter20-second internal collection deadline. Nonblocking stdin/stdout/stderr
collection enforces8MiB complete stdout and1MiB stderr caps. A successful child
must consume the entire raw input, exit0, close both output streams and emit
no diagnostic bytes. Failures preserve exact bounded child bytes/status in
ordinary command.log; output-limit failures explicitly identify retained
prefixes. Cleanup signals only the Popen child; the unchanged outer runner
continues owning and cleaning its entire command group.

CMI data is framed raw input, not artifact paths or normalized provider claims.
The helper caps each header line, raw CMI size16MiB, complete raw batch256MiB,
count20000, output8MiB and declared expanded/heap totals128MiB per CMI. Both
Python and OCaml parse small, big and compressed Marshal headers before native
deserialization. The helper uses exact OCaml5.4.1 Marshal and compiler-libs
format declarations, checking decoded record/list/string/option shapes before
reading metadata. It preserves genuine `None` CRCs; the current binder contract
requires those to refuse. No checksum is filled from another interface.

These are header-declaration and stream bounds, not a hard native heap limit.
OCaml's large-object/custom-deserializer allocation behavior remains inside
the unchanged sampled whole-group policy and exact trusted toolchain/artifact
origin boundary. No claim is made that arbitrary malformed Marshal input can
never exceed a declared heap count or allocate before a sampling stop.

The helper returns one complete JSON document. The wrapper joins every row to
the actual raw size, independently computed BLAKE2b-256, SHA256 catalog pin and
serialized self CRC. The full bytecode/object/ELF decoder then derives provider
rows, imports, globals, primitives, archive order and actual linked initializer
segments. Every linked nonrelocation byte and each global, primitive or literal
relocation is checked against the actual CODE/SYMB/PRIM/DATA sections. Every
input is rehashed and every admitted search tree is enumerated again before
the complete eight-field binder metadata document is printed. Finite checks
do not assert atomicity against write-and-restore.

Successful helper stdout is completely consumed and validated in memory; it is
not a separately persisted artifact. Complete final job38 metadata stdout is
persisted by the unchanged ordinary runner as command.log. Failed child or
post-child validation paths preserve their bounded raw helper stdout/stderr
and actual status in that failed job log. The fixed `outputs=[]` and exact
eight-field successful JSON schema are unchanged.

## Validation and remaining actual work

The author suites contain49 passing source cases:19 byte-format decoder cases,
23 complete in-memory ingress/join/refusal cases and7 synthetic pipe/cleanup
cases. The in-memory child decodes fixture CMI bytes to produce its response;
it never supplies an invented actual provider observation. The fixture output
retains the linked `Std_exit` epilogue after the final explicit bootstrap.
The first ingress harness had a syntax error; its exact source/failure is
preserved. No production entry, filesystem backend or child was exercised.

The ML helper remains uncompiled and unevaluated. Independent review and
actual toolchain/context/source pins, compile/link receipts, metadata/observer
jobs and complete outer terminals are still required. Actual time/RSS/size
feasibility is unmeasured and must not be inferred from these tests. Actual
optional CRCs or unsupported ELF layouts may expose a compatibility refusal;
the reader cannot replace them with guessed metadata.

The artifact observer stays job39, and the clock still spans all39 jobs from
before compile1. Complete146exports/37declarationpairs/46registrations/R0+35,
definition correspondences, actual runtime maps and final recursive audits
remain unchanged obligations. No frozen runtime, binder, dispatch, gate,
canonical proof source or goal-status file was edited.
