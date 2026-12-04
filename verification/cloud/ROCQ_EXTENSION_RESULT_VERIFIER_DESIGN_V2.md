# Read-only audit of completed Rocq extension evidence

This is a source design, not a new verifier implementation or execution result.
The proposed `review_rocq_extension.py` only reads an existing completed build
and returns a review report. It cannot execute, prepare, resume, copy, certify
objects for reuse, or update an accepted checkpoint. All frozen helpers and
actual builds remain untouched. `proof_acceptance=false`,
`full_port_complete=false`, and `usable_as_origin=false` apply to its output.

## API and trust inputs

```python
verify_completed_extension(
    result_path: Path,
    expected_result_sha256: str,
    expected_identity_sha256: str,
    expected_request_sha256: str,
    prefix: Path,
    launch_plan: Path | None = None,
    expected_launch_plan_sha256: str | None = None,
) -> dict
```

Each expected hash must be a caller-supplied, nonempty, lowercase 64-digit
SHA256, checked in the Python API as well as the CLI. A missing digest never
means "hash the current file and trust it." The report identifies all three
anchors and the externally selected canonical prefix. Anchor selection and
mathematical correspondence review remain independent reviewer responsibilities.

The CLI requires `--result`, `--result-sha256`, `--identity-sha256`,
`--request-sha256`, and `--prefix`, and prints JSON to stdout. It has no write,
execution, resume, acceptance, or repair options. A coordinator can separately
capture stdout into a new versioned audit file. Imports disable bytecode-cache
writes before loading helpers. No environment variables or working directories
are changed by the verifier.

The outer request anchor is essential for d68: its identity/result do not hash
`request.json`, which holds source roots, original control paths, and configured
resource limits. The current partial driver additionally requires this hash to
equal `identity.request_sha256`. The existing actual byte-v4 request configures
2 GiB/300s compiles, 2 GiB/1800s kernel, and 7 GiB reserve; it must not silently be
reinterpreted using the current partial driver's 4 GiB profile.

The d68 case additionally requires a caller-anchored reviewed launch plan. It is
optional for the current partial case; when supplied, both path and explicit
lowercase SHA are required and the cross-check is mandatory. The current partial
case's fixed resource profile is independently source-pinned, not configurable.
CLI options are `--launch-plan` and `--launch-plan-sha256` with the same rules.

For the actual byte-v4 audit, the existing launch plan is
`verification/cloud/x64-decline-byte-root-reuse-plan-v4.json`, SHA256
`3ff16d6fec9d7055015b5b1006f716544d342d7808c66bf69240e55512ed4166`.
It contains exact `command_argv`, driver/plan/pin hashes, and origin anchors.
Parse its argv with a separate strict option grammar for the selected frozen
driver, without invoking a main/CLI or running a command. Require every resolved
path, option, resource setting, explicit origin anchor and defaulted value to
match the independently anchored actual outer request. Reject unknown flags,
duplicate scalar flags and mismatched driver names; allow only the producer's
repeated `--source-root` list. Check plan/pin/driver/origin digest fields directly
against the other anchors and reconstructed identity. The launch plan's status
text is not an approval oracle: caller selection of its reviewed hash supplies
the trust boundary, and this helper never claims authorization or mathematical
acceptance merely because a current file calls itself ready.

## Exact supported generations

| Case | Driver source SHA256 | Result/identity form |
| --- | --- | --- |
| Full-origin extension | `d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa` | `extension-result.json`, status `extension_recursive_kernel_check_passed`, identity kind `rocq_extension_v1` |
| Partial-origin extension | `0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417` | `partial-extension-result.json`, status `partial_origin_extension_recursive_kernel_check_passed`, result schema `rocq_partial_extension_result_v3`, identity schema `rocq_partial_extension_identity_v3` |

The source allowlist is checked before and after importing both drivers and
before returning. It includes their exact frozen d68/5172/b640/dependency/runner
helpers. Older e654/953 extension formats, the old37bcd pilot, unknown drivers,
partial/preflight-only results, and failed results are outside this interface.
No successful extension result is treated as an origin for another extension.

## Verification sequence

1. Read the externally anchored result, identity and outer request; reject
   duplicate JSON keys, non-finite numeric values, unexpected schemas/statuses,
   exceptions on a purported success, missing mandatory fields, and affirmative
   proof/full-port claims. Match result identity hash, all origin anchor fields,
   selected prefix, and exact build directory. Relative request paths are
   supported only relative to the pinned helpers' repository root, as in the
   reviewed invocations; receipt paths must corroborate that interpretation.
   Do not guess the original invocation directory or probe alternative paths.
   Validate the anchored launch plan against its strict producer argv grammar
   and compare the whole parsed request, including all limits, as described above.

2. Reconstruct the permitted origin with the frozen verifier: d68
   `verify_origin` for an explicitly anchored b640 fresh kernel result plus its
   reviewed original identity, or current0e7 `verify_origin` for the explicitly
   anchored actual5172 partial certificate. The latter reconstructs the original
   failed fresh generation, exact compiled closed subset, partial copies and
   actual partial kernel. These existing routines run read-only. Preserve
   their complete source/object/version/toolchain/evidence requirements.

3. Validate the complete new source plan and exact full source-pin map; recompute
   target closure and topological validity. Match staged and external plan/pin
   bytes to the anchored identity. Check every current selected source and
   staged `.v` against its pinned hash and allowed source root. The new generation
   must match current source bytes. Older origin generations retain their own
   exact staged source versions; do not falsely require an old failed target's
   source to equal a later reviewed repair in the working tree.

4. Recompute reuse from origin source/import identities and transitive
   prerequisites, requiring a nonempty reusable set. Reconstruct the exact
   identity object, including helper pins, runtime, complete installed toolchain
   inventory, reuse/compile sets, plan/pin hashes, origin-index hash, and the
   applicable resource contract/request hash. Compare it as a whole with the
   caller-anchored identity, not a subset of convenient fields.

5. Reconstruct `origin-index.json` and the complete source-to-snapshot mapping
   using the frozen naming rule, without calling its copying function. Its
   exact key set, source paths, snapshot paths, hashes, origin artifact map and
   flags must match the independently reconstructed origin. Check every
   original and snapshot file; missing, shortened, renamed or extra mappings
   fail. Both original generations remain necessary for partial-origin audits.

6. Reconstruct the exact controls list used by that driver, including canonical
   de-duplication and original path aliases. d68 does not include the outer
   request as a command input; do not invent that historical linkage. Current0e7
   does include it. Check every command's exact input map against those controls
   plus the command-specific source/object prerequisites.

7. Re-run the frozen read-only sort and adjacency receipt validation. Re-parse
   the actual two `coqdep` logs; require exact target closure and import sets,
   then use the observed valid order for compile command sequencing and kernel
   input order. No actual `coqdep` executes. Its two receipt references must match
   the terminal command list and retained records.

8. Re-run the corresponding frozen `verify_modules`. Independently require
   exactly one marker for every planned module and exactly one copy record for
   every recomputed reusable module. Reject extra/missing staged `.v`/`.vo`,
   module markers or copy records. Recompute every prerequisite marker hash,
   source/object pair and immutable destination copy. New/changed modules must
   have real compile receipts; reused modules must have the exact expected
   provenance. Partial copies retain ultimate original compile marker/receipt,
   partial-copy/preflight/kernel/result, and destination prerequisite lineage.
   Apply driver-specific marker schemas: d68's markers omit acceptance flags;
   current0e7 requires explicit false flags. An added true claim is rejected in
   either case.

9. Verify exact current-generation resource policies independently of request
   and receipt agreement. d68 policies derive from the separately anchored
   outer request cross-checked against the independently anchored reviewed launch
   plan, and its fixed historical 384 MiB/45s target rule; dependency
   policy is120s/1GiB. Current0e7 policies derive from its pinned exact-source
   selector and fixed profile, including the512MiB CoreGrowth and six1GiB cases,
   wrong-hash384MiB fallback,45s deadlines, and7GiB reserve. Compare the full
   runner policy, including0.1s sampling and admission/live metric descriptions.
   Check per-module resource markers where the producer writes them. Never
   accept a self-consistent expanded cap in both raw request and receipt.

10. Reconstruct the exact terminal command list: sort, adjacency, every new
    compile in observed order, and one final whole-target recursive kernel.
    Its references must exactly match retained records and module markers.
    Require the current build's direct `evidence/*/receipt.json` set to equal
    this list; failed or unlisted attempts cannot masquerade as a fresh complete
    generation. Origin evidence is checked under its own generation semantics.

11. Verify the final actual `coqchk -silent -o -R . ConLeche ...` receipt against
    all planned targets, all staged source/object pairs, exact controls, tool
    hash, successful child exit, output/evidence hashes and expected kernel
    resource policy. Parse its raw log using the frozen four-category summary
    checker. Require all four categories empty and exact equality to the
    terminal result, along with exact targets/counts/reuse/compile counts and
    `recursive_kernel_checked=true`. This check is mandatory even for all-reuse
    builds. No outer process exit code is inferred from the child receipt.

12. Reconstruct the full origin again, recheck the whole selected toolchain
    inventory (including added/deleted files), all recorded metadata/artifact
    hashes, all original/current/staged sources, control paths, result/identity/
    request anchors, exact relevant file sets and helper code. Any mutation
    during review fails. Only then return a report with verified execution
    evidence scope and explicit false acceptance/full-port/origin-use flags.

The whole-object comparisons and outer manifest checks supplement the frozen
validators; they do not replace those validators with a weaker new abstraction.

## Inherited resource-policy scope

The old fresh b640 identity does not record its configurable command-line
resource profile. Existing origin verifiers validate raw command requests and
receipts, but cannot derive a separately approved baseline/kernel cap from that
identity alone. The new audit must distinguish this from the exact current
extension profile rather than invent inherited settings or apply current caps
retroactively. It can enumerate and validate all inherited raw policies, fixed
producer target/dependency/version limits, common reserve/sampling and receipt
hash linkage. If independently approved ancestor resource limits are required,
an additional externally anchored ancestor-policy manifest is necessary; that
manifest/API addition should be agreed before implementation. This does not
weaken the existing final guards or the new generation's exact policy checks.

## Report schema

Use a new `rocq_completed_extension_readonly_review_v1` schema with:

- `status=execution_evidence_verified`, selected supported format/driver and
  exact verifier/helper hashes.
- Explicit result/identity/request and applicable launch-plan anchors, canonical
  build/prefix, origin
  anchors, exact source-plan/pin hashes, targets, module/reuse/compile counts.
- Exact current command references and resource policies, raw kernel reference,
  four empty categories, and metadata/artifact manifests or their complete
  retained hashes/counts. Inherited policy scope is separately stated.
- `proof_acceptance=false`, `full_port_complete=false`, `usable_as_origin=false`,
  `compiler_or_kernel_executed=false`, and no mathematical-scope acceptance.

Failure returns no success report and the CLI exits nonzero. The source audit
must verify this module never calls driver mains, `linux_job.run`, subprocess
creation, `flock`, preparation/copying, or any proof-prefix mutation.

## Synthetic review cases before actual use

Use isolated fake tools/objects/evidence with all process creation, runner and
shared-lock entrypoints forbidden. Production entrypoints are never patched to
execute a proof. Test both formats, including all-reuse and one-new-module
successful fake generations, then independent adversarial cases:

- Missing/None/uppercase/short/wrong anchors; duplicate JSON keys; NaN; wrong
  result filename/schema/driver; failed/partial result; missing final kernel;
  extension result supplied as an origin; mismatched prefix/build.
- Missing d68 launch plan/anchor, wrong launch-plan SHA, changed argv limits,
  mismatched plan/source pins/origin hashes, unknown flags or duplicate scalar
  flags, partial optional-plan path/hash mismatch, and an unchanged request whose
  independently anchored launch plan specifies different options.
- Mutated d68 outer request that remains self-consistent with changed raw
  receipt policies while the original external request hash stays fixed.
- Changed current or staged source, complete pins, plan imports/order/targets,
  omitted/unrecognized source, transitive changed prerequisite marked reusable,
  extra `.vo`, missing/extra marker or copy record, altered origin source/object.
- Changed original identity, partial certificate/preflight/copy, snapshot path
  map or raw origin evidence, including internally rehashed fake chains.
- Altered prerequisite marker hash, destination copy source/object, compiler
  argv/cwd/executable/input/output map, missing raw evidence, and true proof
  claims. d68's legitimate absent marker flags must still pass.
- Different sort or adjacency, duplicate/missing command labels, reordered
  compile list, hidden failed/unlisted receipt, and kernel checking only a
  proper target subset.
- Wrong-source1GiB or512MiB allowance; larger cap, longer timeout, lower reserve
  or changed sampling in both raw request and receipt with their references
  rehashed; missing/wrong current partial module policy marker.
- Nonzero child exit, missing/duplicate/nonempty unsafe category (test all four),
  altered raw kernel log, wrong terminal counts/category map, changed control
  or origin after the first verification pass, and prefix inventory growth.
- A read-only guard forbidding filesystem writes during verification, proving
  neither success nor failure changes fixtures, helper files or environments.

Existing manual actual-byte/writer correspondence reviews remain independent;
the proposed helper would consolidate evidence reconstruction only.

Version note: v2 preserves v1 and adds the coordinator-requested externally
anchored launch-plan cross-check, mandatory for d68 and optional-but-enforced
when supplied for current0e7. No implementation or build was changed.
