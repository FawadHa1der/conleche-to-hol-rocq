# Extension from a separately certified partial Rocq build

`rocq_extend_partial.py` is a separate entrypoint. It imports and pins the
immutable extension verifier `rocq_extend.py` at `d68c6f2a…` and partial verifier
`rocq_partial.py` at `5172bd4b…`, together with their frozen fresh driver,
dependency helper and process runner. No proof-execution entrypoint is patched,
and no earlier driver or certificate is rewritten.

The required `--partial-result` and explicit `--partial-result-sha256` must pass
the frozen strict partial-certificate verifier. That result hash anchors its
preflight, the original fresh identity, original full source/dependency contract,
successful compiler receipts, copied subset objects and new partial kernel
receipt. A pending preflight or success-shaped status without the complete actual
kernel chain cannot serve as an origin. The complete selected toolchain inventory
must still match the original generation.

The actual 583-module certificate at
`/workspace/.proof-native/linux-push-writer-partial583-v1/partial-result.json`
has SHA256
`66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3`.
The source candidate verified this certificate read-only; that observation is
not an extension execution result or acceptance of the failed writer target.

The new plan must be exactly the dependency closure of its targets, and a
complete independently reviewed new-source pin map is mandatory. Changed sources
are represented by new hashes in this map, without modifying old staged source
versions or historical records. New sources are staged into a fresh directory.
The new generation runs its own authoritative `coqdep` sort and adjacency checks
before reusing any object.

Reuse is allowed only for a module inside the certified partial subset whose
source hash and import set match and whose entire transitive prerequisite set is
also reusable. A failed or uncompiled original module is absent from that set
and must compile, even if an unreceipted old `.vo` happens to exist. Changed
modules and all their affected dependents compile. Reused bytes are copied
exclusively with hash checks, fsync and read-only permissions.

Every reused-object record explicitly retains all three stages of provenance:

- Ultimate original compiler receipt and compile-marker SHA256, source/object
  hashes and original reviewed fresh identity.
- Partial-audit copy record, reviewed preflight, actual partial kernel receipt
  and the complete partial-result SHA256.
- New destination object hash and every destination prerequisite marker/source/
  object hash.

All original and partial metadata/raw command evidence is preserved again under
the new build's `origin-evidence/`; `origin-index.json` maps original absolute
paths to copied paths and hashes. Both older generations must remain intact.
New compiler and copy markers use distinct kinds. Every marker/copy/terminal
record retains false proof/full-port acceptance flags.

Immediately before and after the new whole-target kernel audit, the driver
reconstructs the strict partial certificate, checks the complete original
toolchain and source/object chain, checks all preserved evidence snapshots and
new sources, verifies both new dependency receipts, and verifies every new
compiler/copy/prerequisite record. Each guarded command also checks the new
driver, pinned helpers and generation control files before and after execution.

A recursive `coqchk -silent -o -R . ConLeche` of all new targets is mandatory,
including when every object was reused. Its actual successful receipt and all
four empty unsafe-assumption categories are verified before writing
`partial-extension-result.json`. The distinct result schema is
`rocq_partial_extension_result_v1`; neither frozen verifier accepts it as a new
origin. Resume and extension-of-extension are deliberately unsupported.

An illustrative command after the new source-plan and driver reviews, and only
when the coordinator assigns the serial compiler slot:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_extend_partial.py \
  --partial-result /workspace/.proof-native/linux-push-writer-partial583-v1/partial-result.json \
  --partial-result-sha256 66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3 \
  --plan /absolute/reviewed-repaired-plan.json \
  --source-pins /absolute/reviewed-complete-source-pins.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build /absolute/fresh-partial-extension-directory
```

This example is not execution evidence. Resource defaults and historical special
target caps remain those of the reviewed extension workflow. Actual headroom must
admit the configured cap and reserve; no shared-lock or memory policy is weakened.
Tests use temporary fake source/object/tool files and narrowly mocked runner
calls, with real process creation and shared-lock access forbidden.

Even a successful extension is fresh compilation/reuse and recursive kernel
evidence only. Independent source, statement and correspondence audits are still
required before any accepted boundary or count changes. `full_port_complete=false`
remains required.
