Feasibility review only. A separately versioned certificate and consumer can
legitimately reuse the objects of a completed, independently accepted Main
extension without recompiling its unchanged closure. Nothing in this review
implements that route, observes the active Main build, certifies a result, or
authorizes a proof job. All present acceptance and completion flags remain
false. The proposed first version should support exactly the frozen Main
producer and one selected accepted generation, not arbitrary extension chains.

The inspected Main producer is `rocq_extend_main_partial.py` SHA256
`1b44c32cb467adc288cc06d108c9eb6cc33251a1c5f862f091884d71f2a88ad2`.
Its completed-result auditor is `review_rocq_main_extension.py` SHA256
`573652ed38905ccb81738244aac410e0e2ecffe7197f6281414ffb1d31becd44`.
The latter uses the pinned `review_rocq_extension_v3.py` pure audit helpers
SHA256 `35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281`.
No imported verifier function was invoked in preparing this review.

The existing formats deliberately do not permit this reuse. Full-origin
`rocq_extend.py` d68c6f2a accepts only the frozen b640 fresh-driver kernel-result
filename/identity, with explicit result and identity anchors. Partial
`rocq_partial.py` 5172bd4b accepts a b640 compiled prefix and creates a distinct
certificate only after its own recursive kernel audit. The 0e7 partial adapter
accepts only that strict partial certificate. Main 1b44 delegates its origin
gate to that unchanged adapter. Auditor 573652 returns
`usable_as_origin=false`; that field and all frozen implementations must remain
unchanged. Renaming a Main result, manufacturing a b640/5172 result, flattening
copy markers into compiler markers, changing a dispatcher, or monkeypatching
an import would not establish the missing certificate contract.

Unlike a failed fresh prefix, a successfully completed Main generation would
already have a whole-closure recursive kernel result. A new reference
certificate need not repeat that same kernel solely to attest unchanged
bytes, provided it reconstructs the entire accepted lineage and retains that
kernel as the evidence. The recommended first version is a certificate of the
preserved Main build with preserved metadata snapshots, not a relocated build
or a replacement historical result. The next extension still runs fresh
coqdep and a mandatory full recursive coqchk on its own closure. If a future
design instead changes objects, toolchain, logical mapping, kernel scope, or
origin availability, this argument no longer supplies a shortcut.

Before a certificate is even prepared, the coordinator must supply explicit
lowercase SHA256 anchors from independent review for the terminal Main result,
Main identity, Main request, final read-only auditor report, and independent
bounded acceptance record. The outer-process terminal record and launch
authorization/resource review should be separately anchored: 573652 records
`outer_process_exit_status=null` and cannot establish that the outer producer
was collected or that its final file is quiescent. The independent acceptance
record must name the exact source-plan/pin hashes and target scope. A successful
command or a report filename alone cannot substitute for these anchors. No
active, interrupted, `not_passed`, missing-result, or exception-bearing
generation is eligible. The expected 1,722 total and 269 reused/1,453 compiled
are a proposed boundary to confirm from an accepted record, not observed facts
or sufficient acceptance criteria in this review.

The separate certificate data should include all of the following, with a
closed schema, strict JSON parsing, exact primitive types, and explicit hashes:

- Distinct certificate schema/version and issuer/verifier source hashes, plus
  every pinned producer/helper hash. A separate allowlist identifies the exact
  future consumer that may use this format. Future consumer results themselves
  are not valid origins in version 1; no general chaining or resume is added.
- Original lexical Main result/build/prefix paths; result, identity, request,
  external and staged plan/pin hashes; exact ordered targets and module set;
  original source roots and each source's lexical/resolved path and SHA256.
- The exact anchored Main audit report and independent bounded acceptance,
  outer-terminal and reviewed launch records, including what each does and
  does not certify. Historical reports are immutable references; a new gate
  must rerun verification rather than trust their status strings.
- Exact runtime variables, tool executable paths/hashes, complete `bin`/`lib`
  inventory and file set, and inherited b640 version/`-where` receipts. All
  generations must use the same pinned Rocq/OCaml installation. No Mac object,
  host wrapper identity, changed library, or ambient override is substituted.
- Main coqdep-sort and adjacency references and hashes, their raw outputs and
  complete input/control inventories; exact validated graph, order and target
  reachability. Keep the ultimate fresh full-plan coqdep records and the
  partial subset/frontier records too, including uncompiled original staged
  source provenance required by the frozen partial verifier.
- A closed module map for all certified modules. Each row records its source
  and object hashes, imports, Main marker path/hash and dependency-marker
  hashes, and an explicit origin kind. The kind determines one of the two
  complete compiler/copy lineages below; a generic untyped `receipt` field is
  insufficient.
- Complete Main kernel reference, executable identity, exact command/cwd/
  logical mapping/targets, all source/object/control inputs, raw log and
  assumption categories; exact command sequence and resource contract. Keep
  the inherited partial kernel/preflight and ultimate generation identities.
- Complete metadata and artifact manifests, original-to-snapshot mapping,
  exact inventories for every owned evidence/source/object/marker/copy tree,
  and persistent lexical path/alias bindings. Snapshots supplement the required
  original generations; they do not authorize deleting or relocating them.
- `proof_acceptance=false` and `full_port_complete=false`. A separate narrowly
  named reuse-eligibility field may identify the permitted consumer and scope;
  it must not overwrite the old audit's `usable_as_origin=false` or claim
  mathematical/project completion. Every certificate and copy has its own
  exclusive immutable file and externally reviewed hash.

For a module actually compiled by Main, its ultimate compiler is that Main
coqc invocation. The row must retain the Main compiler receipt/request/raw
evidence, executable, exact inputs/outputs, actual source and object, source
plan/pins, and prerequisite Main object/marker hashes. Its prerequisites can
themselves be inherited copies; recursively checking those links is necessary.
The Main whole-kernel result certifies the complete resulting closure. Do not
invent an earlier b640 compile receipt for these modules.

For a module reused by Main, retain the complete chain: original b640 compiler
receipt and marker/source/object -> partial byte-copy record and original
prerequisite hashes -> partial preflight/copy manifest and actual partial
kernel certificate -> Main byte-copy record and Main prerequisite markers ->
Main whole-kernel result. The Main copy is not a compiler execution. Every
edge must match the exact source/object bytes and the original recorded
dependency graph. The certificate may normalize this graph into indexed
records, but cannot discard intermediate copies, kernel evidence, or original
identity/source-provenance anchors. Reject missing nodes, conflicting hashes,
unknown origin kinds and cycles.

Certificate issuance and every future consumption must call the frozen Main
auditor with all three explicit anchors, reconstruct the closed module map,
and validate the independent acceptance/terminal anchors. Validation needs
both before-and-after full passes: the complete ultimate fresh and partial
chains, Main source/object/control files, snapshots, code hashes and complete
toolchain inventory must remain identical. Use 35c's strict JSON/byte/file-set
and path-binding guards, not only the older resolve-first Evidence class.
Persist the certificate's accepted resolved identities and lexical aliases;
then also capture/check bindings around each new verification/copy operation.
Same-byte symlink retargets, replaced ancestor directories, extra attempts,
missing files, new library files, and late changes after the final inventory
pass must be rejected. Do not compare only content hashes while claiming
stable origin identity. Exact copied snapshot trees must have no symlinks;
the new destination must not alias any source, prior evidence, prefix or
ancestor. Exclusive byte copies with pre/post hash checks, fsync and readback
are required; no hard-link reuse or in-place source mutation is suitable.

There is a practical source-path constraint. Auditor 573652 checks the current
external source paths from the Main plan as well as the staged `.v` files.
All those old paths must still contain the accepted Main bytes. Changing an
old source in place will invalidate the certificate even when the future
reuse selector would recompile it. Preserve the accepted checkout/path tree
and put changed future source versions in separate explicitly reviewed roots
and a new plan. Add-only 1,723 work can preserve the old paths directly. This
first design must not weaken 573652 or silently substitute staged snapshots
for the externally bound sources. Portable archive restoration or intentional
inode/path migration would need a distinct reviewed migration design.

The future consumer needs a fresh nonexisting build, an explicitly anchored
certificate, an explicit complete new source map and pins, reviewed source
roots, and an independently reviewed resource/launch contract. Validate the
origin and the proposed plan before creating output. Stage the exact new
sources and controls, then run actual coqdep sort and adjacency and compare
them to the planned closure before any object copy/compile. Select reuse in
topological order: same module name, same source hash, same imports, and all
dependencies already reusable; additionally the destination prerequisite
objects must equal their certified origin hashes. A changed dependency
invalidates every transitive dependent even if its source text is unchanged.
Unknown/new/changed modules compile. New copy records must bind the new
certificate and destination prerequisite markers while retaining the complete
ultimate lineage. No receipt for a copied object may be presented as a new
compiler receipt.

The future result must reconstruct its exact plan/identity/request/commands,
all markers and copies, and run coqchk over every target of the full new
closure with all `.v`/`.vo` and control inputs, even when every object is reused.
Require exactly one context summary and all four unsafe-assumption categories
exactly once and empty; an exit code or a reported summary alone is not enough.
Recheck the complete origin, snapshots, new sources/objects/dependencies,
code, certificate, alias topology and toolchain immediately before and after
that audit and before emitting the terminal result. Any failure preserves
evidence and produces no passing result or resumable directory.

Resource policy is part of the lineage, not a performance suggestion. Verify
Main's anchored 12 GiB/300 s ordinary compilation, 16 GiB/3,600 s kernel,
7 GiB reserve, 1 GiB/120 s coqdep, and exact-source historical exceptions from
0e7. Preserve all inherited receipt policies unchanged. For the original b640
generation, 573652 explicitly says configurable CLI authorization is absent
from its identity: validate recorded policies and any separately anchored
authorization actually available, but do not fabricate a historical policy
anchor. Future policy must be independently fixed and hashed, including the
unchanged runner's admission, process-group RSS sampling and live reserve
rules. Retain request/admission/samples/final-memory logs and check visible
OOM counters at the scoped independent resource audit; sampling is neither a
hard cgroup allocation limit nor a guarantee of future capacity. Hash-bound
raw samples alone must not be described as a new independent sample/OOM
analysis unless that analysis has actually been performed. Avoiding 1,453
compilations does not remove full inventory hashing, provenance verification,
disk-copy costs, or the next complete recursive kernel audit.

Required isolated regressions before implementation could be cleared include:

1. A mixed fixture with one Main-compiled module depending on an inherited
   copied module, both ultimate compiler chains valid; an add-only target
   reuses the full certified closure, compiles only the addition, then checks
   the whole closure. A separate all-reused fixture must still run the kernel.
2. Missing/None/malformed anchors, active or failed Main state, no independent
   acceptance or outer-terminal record, forged producer/schema/filename,
   unknown certificate kinds, recursive certificate cycles and second-level
   consumer-result chaining. Preserve rejection by every old frozen gate.
3. Tamper every generation's identity, source, object, compile marker,
   prerequisite object/marker, original compile receipt, both copy layers,
   partial preflight/certificate/kernel, Main controls/kernel, snapshot/index,
   and certificate row. Include self-consistent internal rehashes to confirm
   rejection against independent external anchors and reconstructed policy.
4. Missing/forged old or new coqdep adjacency, nonclosed subsets, disconnected
   extra modules, duplicated targets, unknown imports, changed direct and
   transitive dependencies, fake unchanged-source reuse, and failed/uncompiled
   modules smuggled through a copy row. Module counts alone must never pass.
5. Wrong kernel target subset, missing/duplicate context summary, each nonempty
   category, forged summary, command failure despite a success-shaped result,
   hidden attempts, and mutations after kernel completion or the final origin
   pass. Inputs must include every new control/certificate and prerequisite.
6. Missing/extra/replaced toolchain files and launchers, wrong runtime mapping,
   ambient overrides, wrong historical exact-source policy, and coherently
   rehashed request/receipt/marker resource-policy forgery.
7. Same-content alias retargets at current source, original external provenance,
   compiled/copy/evidence directories and ancestors; inode replacement; cycles;
   symlink/hard-link destination overlap; changes after the last inventory;
   missing/extra snapshot files and conflicting path/hash records.
8. Exclusive creation, partial preparation failure, no resume or overwritten
   certificates, actual originals remaining mandatory, and all true/nonboolean
   acceptance flags, duplicate JSON keys and nonfinite numeric values refused.

Tests should use only temporary fake bytes and mocked runners, with real
Popen/run/flock paths forbidden. Source review must independently inspect the
new schema/issuer/consumer and reproduce the exact module-lineage map. After
terminal Main acceptance, a separate read-only actual validation is required
before any issuance. The coordinator then reviews the concrete certificate
and future launch plan before the serial proof slot is used. No such tests,
actual validation, issuance, implementation, or proof runs occurred here.
