# Independent partial-origin extension source review

The separately named partial-origin extension driver is cleared for a
coordinator-scheduled run with an independently reviewed new source plan. This
is source and fake-test clearance, not an executed corrected 879-module build
or source/correspondence acceptance.

Reviewed candidate hashes:

- `rocq_extend_partial.py`: `e6541f8400fbc802174bf218d5688f5d716f15af77382bb4d17d1d0c0372559d`
- `test_rocq_extend_partial.py`: `c32a43d794452d308d6345e5d56173d99f2e9f6d01f21090df32d761cc7c95d9`
- `ROCQ_PARTIAL_EXTENSION.md`: `08ec10a4f32d0aff00d5e6d073e39e5c31eccd2dbccf778aa75c7cf4947eead2`

The complete driver, documentation and tests were inspected. No blocking source
issue was found. The full-origin extension verifier `d68c6f2a...`, strict partial
verifier `5172bd4b...`, fresh driver `b640fdbc...`, dependency helper `e2edb01b...`
and runner `d6b55ade...` remained unchanged; complete hashes are bound in the
independent report. No frozen entrypoint was edited or patched by this reviewer.

The driver requires an explicit partial-certificate SHA256 and invokes the
frozen strict verifier. That chain binds the partial preflight, original fresh
identity and complete source/dependency/toolchain contract, original successful
compiler receipts, partial copies, actual partial kernel receipt and empty
assumptions. Only the certified subset enters the reusable module map. An old
uncertified `.vo`, including one left for a failed target, cannot supply reuse.

For every copied object, lineage retains the ultimate original compiler receipt
and marker, original reviewed identity, partial copy record, partial preflight,
partial kernel receipt, complete partial-result hash, source/object hashes and
new destination prerequisite marker/source/object hashes. The driver preserves
all verified old and partial metadata/raw evidence under a new origin index.
Both older generations remain required to be intact and unchanged.

The new plan must be exactly the new target dependency closure with a complete
explicit source-pin map and checked source roots. New authoritative dependency
sort and adjacency must agree before any copy or compilation. Reuse requires
unchanged source hash/import set and reuse of every transitive prerequisite;
all other modules compile under the unchanged guarded runner and historical
special resource caps. Sources and objects are copied exclusively with checked,
durable, read-only bytes into a fresh destination.

The driver checks pinned code and control files around every command. Before
and after the final kernel run it reconstructs the entire strict origin chain,
checks the original complete toolchain, all evidence snapshots, current/staged
new sources, both new dependency receipts, and every destination compilation or
copy/prerequisite record. A new recursive kernel audit of every new target and
its full closure is mandatory even if every module was reused. The exact
kernel input receipt and all four empty unsafe-assumption categories are
verified before terminal success. No resume or extension-of-extension route
exists in this format. Acceptance and completion flags remain false.

All 19 candidate tests plus six independent reviewer tests passed: 25 total,
zero failures and zero errors. The added cases verify preservation of all
ultimate/partial metadata and source/object artifacts; reject internally
rehashed but invalid original compile-marker lineage; reject a rehashed new
compiler receipt missing a prerequisite; reject a rehashed final kernel receipt
missing a reused object; reject a rehashed unsafe partial-origin kernel
certificate; and require complete new source pins before any new job.
Rehashing these negative fixtures ensures the failures exercise semantic
lineage rather than merely stale digests.

The candidate tests also exercise mandatory compilation of uncertified old
objects and new targets, authoritative dependency disagreement before reuse,
all-reused whole-target auditing, no resume/chaining, kernel failure and unsafe
assumptions, and mutations to original, partial or new evidence/artifacts.
Every fixture is temporary and contains fake tool/object bytes. Real
`linux_job.run`, `subprocess.Popen` and `fcntl.flock` were forbidden by raising
mocks except for narrow fake-runner substitutions. No actual extension or
proof command was launched by the reviewer.

The actual partial583 origin had already been independently audited read-only
in `evidence/partial583-independent-v1/actual-review-v1.json`, SHA256
`83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332`.
That report binds certificate
`66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3` and
does not accept the failed writer target or original 879-module plan.

Source-review evidence:

- `evidence/rocq-extend-partial-independent-v1/audit-source-v1.py`
- `evidence/rocq-extend-partial-independent-v1/synthetic-tests-v1.log`
- `evidence/rocq-extend-partial-independent-v1/review-v1.json`

Clearance applies only to the pinned candidate and helpers above. An actual
successful corrected build and full recursive kernel audit, followed by an
independent source/statement/correspondence review, remain necessary before any
accepted boundary advances. `full_port_complete=false` remains required.
