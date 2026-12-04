This separately named v2 consumer corrects the rejected v1 source 7171 late
new-evidence gap. The canonical v1 file, issuer ad1 and every original source,
test, diagnostic and rejection record remain unchanged. Issuer v3 at 355f70ba
was frozen and independently reviewed first (review d67b1497); this consumer
pins that exact source and accepts only its v3 certificate/verified schemas.
No v2 certificate or v1 consumer authorization is adapted. A future separate
consumer authorization must bind this exact v2 source and that exact v3 issuer.

The correction returns the complete Audit from closure_guard, retains the
post-kernel instance, and rechecks it after the final kernel-only and immutable
checks immediately before result publication. That retained observer includes
all new dependency/compiler/kernel receipts and raw evidence, exact staged
source/object, compiled-marker, copy-record and final attempt inventories,
snapshot files and path bindings. The pre-kernel attempt set is deliberately
not retained across creation of the legitimate kernel attempt. This preserves
failure evidence and does not change source selection, copy lineage, tool
commands, resource policies or kernel requirements. Distinct v2 result,
identity, index and resource-profile schemas identify the corrected producer.
The final audit remains a finite repeated observation, not an atomic lock.

This is the source contract for the separate
`rocq_extend_main_certified_v2.py` consumer. It supplies no actual consumer
authorization, certificate, baseline preparation, launch or completed audit.
The issuer v3, Main producer/auditor, full and partial helpers, and every
historical `usable_as_origin=false`/no-chaining gate remain unchanged.

The only supported origin is a reference certificate issued by the frozen
`rocq_main_origin_certificate_v3.py` at SHA256
`355f70ba548bf4b2caa4a6403654af736742a2f3aef21526c4412d36bb307bb0`.
That issuer's full request, terminal, bounded-acceptance and consumer-review
contracts apply unchanged. The consumer invokes its complete read-only
validator, including the independent saved Main audit and both verification
passes, and requires the returned `usable_only_by` to equal this concrete
consumer's canonical filename and exact source hash. Merely placing this file
in the repository cannot authorize or issue a certificate. The independent
consumer authorization must be produced separately after source review.

The CLI requires these paired options and permits no resource overrides,
resume flag or alternative origin type:

- `--certificate` and `--certificate-sha256`;
- `--plan` and `--plan-sha256`;
- `--source-pins` and `--source-pins-sha256`;
- `--prefix` and `--build`;
- optional repeated `--source-root` for explicit additional source roots.

All three SHA anchors must be complete lowercase digests. The certificate
must bind the selected unchanged installation and the reviewed concrete
consumer. Sources may be under the repository or the explicit roots. Their
original lexical paths and aliases are retained and checked; they are not
silently replaced by resolved names for verification. A destination must be
fresh, canonical, free of symlink ancestors and disjoint from the certificate,
all original generations, toolchain and required inputs. Existing directories
are never resumed. `COQPATH`, `ROCQPATH`, `OCAMLPARAM` and `OCAMLRUNPARAM`
overrides are rejected before creation.

The new plan has exactly `schema`, `scope`, `module_count`, `order`, `modules`,
`targets`, `proof_acceptance` and `full_port_complete`. Schema is primitive
integer 1, scope is a nonempty string and module_count is the exact primitive
integer count. Order and targets are lists. Each module row has exactly
`path`, `sha256` and `imports`. Module names, hash syntax, unique topological
order, unique import lists, target membership and the complete target closure
are checked by the pinned dependency helper. No disconnected extra modules
are accepted. The pins object must exactly equal the complete module/hash
map. Duplicate JSON keys, nonfinite numbers, unknown plan fields or numeric
substitutes for false flags fail. The plan scope string is metadata, never a
mathematical acceptance claim.

Reuse is computed through the topological closure. A module can be copied
only when its source hash and import set match the certified module and every
dependency is itself reusable. A changed source or import set invalidates all
its transitive dependents. An empty reusable set is refused in favor of a
fresh build. The actual new `coqdep -sort` and full adjacency commands execute
before any object is copied or compiled. Their complete guarded receipts and
parsed outputs must match the new closure, including before and after the
future kernel. Predicted source dependencies never replace actual coqdep.

Each reused object is an exclusive durable byte copy. Its destination
prerequisite object hashes must equal the certified generation's prerequisite
hashes; destination source/object/marker hashes are included in its new copy
record. `kind=certified_main_byte_copy_not_compilation` contains the exact
certified module row, the certificate and issuer anchors, Main build and
kernel receipt, source/destination object paths and hashes, module source hash,
and complete destination prerequisites. A direct Main compiler origin keeps
its Main compiler receipt, marker and resource policy. An inherited origin
keeps the entire original compiler -> partial copy/kernel -> Main copy/kernel
record. Nothing is relabeled as compilation, and no earlier generation can
be discarded after copying.

Each compiled marker has `kind=compiled`, the exact actual compiler receipt,
resource policy, source/object hashes and destination prerequisite markers.
Each reused marker has `kind=reused_main_certificate`, its exact copy-record
reference and the same prerequisite binding. Every staged source, object,
marker, copy record and control/snapshot file must be an exclusive regular
single-link file. Full lstat identity (device, inode, mode, uid/gid, link count,
size and modification/change timestamps) is captured and rechecked. The
consumer enforces exact source/object, marker and copy inventories.

The ordinary compiler policy is fixed at 12 GiB/300 seconds, the recursive
kernel at 16 GiB/3,600 seconds, dependency queries at 1 GiB/120 seconds, all
with a 7 GiB reserve. Exact historical push/writer source exceptions are
delegated without modification to Main producer 1b44 and helper 0e7. The
consumer records its nested fixed Main resource contract, validates every
new request/receipt against the selected policy, and retains all inherited
raw policy/resource evidence through the certificate. It does not fabricate
missing historical independent authorization for b640's configurable limits.

The fresh build contains exclusive `request.json`, source-plan/source-pins
copies, `origin-index.json` and `identity.json`. The index has distinct schema
`rocq_certified_main_origin_index_v2`, the entire verified certificate report,
the deterministic complete metadata snapshot map, a true
`all_original_generations_required` flag and both false flags. Snapshots cover
all verified metadata and raw receipts/logs, while original source/object
locations remain mandatory. Every copied byte is checked against its original
and the exact file/directory tree is retained; extra empty directories are
rejected too. No snapshots are accepted as relocation of an original.

The distinct `rocq_certified_main_extension_identity_v2` binds this source,
every frozen helper, fixed resource contract, request and complete source
anchors, certificate and index hashes, full toolchain and tool inventories,
runtime paths and exact reused/compiled lists. Every child receipt includes
the five destination controls, externally anchored plan/pins, certificate,
consumer and all pinned helper files as inputs, in addition to its actual
source/prerequisite inputs. The index transitively binds all issuance-request,
terminal, acceptance, audit and original-generation controls.

Before and after each new tool command the producer rechecks current source
paths, origin metadata/artifacts/aliases, all owned identities, controls,
snapshots and complete selected toolchain inventory. Before and after the
whole recursive kernel it also repeats the entire issuer verification and
requires the same returned certificate hash/path/identity and payload, then
reconstructs all destination compile/copy/dependency receipts. A fresh
recursive `coqchk -silent -o` over every target is mandatory, even when every
object was reused. Exactly one valid context summary with all four categories
empty is required. Failures retain a distinct not_passed result; passing
commands do not imply mathematical acceptance.

The terminal filename is `certified-main-extension-v2-result.json`, with schema
`rocq_certified_main_extension_result_v2`. On success its status is
`certified_main_extension_recursive_kernel_check_passed`. It binds the driver,
issuer and origin certificate hashes, ordered command receipt references,
fixed contract, ordered targets and exact source/reuse/compile counts,
recursive-kernel flag and receipt, all-empty assumption summary, and the
already validated identity/request/plan/pins/index anchors. These anchors are
not replaced by fresh unverified hashes after the final guard. Its scope is
execution of this one extension only. `usable_as_origin`, `proof_acceptance`
and `full_port_complete` are always false. No old helper or issuer accepts
this result as another origin, and this consumer has no second-generation
certificate route.

Current external Main source paths must remain immutable. A future changed
source needs a separate reviewed path/root. The certificate's independent
correspondence claims remain as bounded as originally reviewed: successful
extension execution cannot establish an omitted outer-worker entry bridge,
old-worker recurrence, unrestricted scheduling/fairness, native identity,
cross-system composition or project completion. Source/module additions need
their own independent mathematical review.

All checks are finite repeated filesystem observations, not an atomic
snapshot or protection against an adversary that changes and restores bytes
between checks. The single coordinator remains responsible for preserving
inputs and admitting one actual proof workload. This source adds no private
locks and delegates actual process admission/resource enforcement solely to
the unchanged guarded runner. No actual invocation is authorized by this
document.

The accompanying tests construct only temporary fake original/partial/Main
generations and a temporary explicitly synthetic consumer-review record that
references these source bytes. They run the real issuer/consumer validation
logic with fake receipt generation; tools are nonexecutable fake content.
Real `linux_job.run`, `subprocess.Popen` and `fcntl.flock` paths are blocked,
and actual `/workspace/.proof-native` access is forbidden by an audit hook.
Synthetic certificate success never becomes an actual certificate or source
authorization. The test log and manifest record source-only status with all
acceptance flags false.
