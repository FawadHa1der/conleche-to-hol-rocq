# Verified Linux Rocq extension, version 1

`rocq_extend.py` is a separate candidate driver. It does not modify the frozen
fresh driver, dependency helper or process runner. It is source infrastructure,
not a completed extension replay or correspondence proof.

The only permitted origin is a completed `rocq_fresh.py` generation produced by
driver SHA256 `b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f`.
The caller must supply one explicit `kernel-result-*.json` path and its SHA256,
plus a separately reviewed SHA256 for the origin `identity.json`. The original
fresh terminal result does not bind that identity file, so its independent
anchor is mandatory; recalculating an expected hash from unreviewed current
bytes would defeat this guard.
The older X64Words pilot, extension generations, incomplete builds, and resume
are deliberately unsupported. The selected prefix's entire `bin`/`lib` file
inventory, runtime paths and four tool hashes must equal the origin inventory;
even added library files cause refusal.

Before reuse, the verifier reconstructs the origin's accepted/pending/explicit
source provenance and checks the staged plan, sources, compile markers, exact
compiler commands, every direct prerequisite object, output objects, executable
identity, request/receipt agreement and all linked raw evidence hashes. It
verifies retained authoritative `coqdep` order and adjacency and the exact
recursive `coqchk` command, complete source/object inputs, successful child
receipt, and all four empty unsafe-assumption categories. Every origin module
must belong to the transitive closure of its audited targets. A successful
status field alone is insufficient.

The new source plan must also be exactly its target dependency closure. A
complete explicit module-to-SHA256 source-pin file is required, including all
unchanged sources. This permits deliberately changed sources only under a new
independently reviewed pin map; it neither overwrites historical provenance nor
grants correspondence acceptance. Source paths must resolve beneath the
repository or an explicit `--source-root`.

The destination is a fresh directory. All sources are staged exclusively, with
hash checks and durable writes. Its own `coqdep -sort` and adjacency commands
must agree with the proposed plan before any object is copied. A module is
reusable only when its source hash and local import set match the origin and
every local prerequisite is itself reusable. Thus changes propagate through
the whole dependent graph even if a dependent's source text is unchanged.
All other modules compile under the existing serial resource guard, including
the historical special caps for pending push/writer targets.

No Mac object or unreceipted object is imported. A reused `.vo` is an exclusive,
fsynced, read-only byte copy with matching source/destination hashes. Its copy
record explicitly says it is not compilation and links the original compiler
receipt, original kernel-result hash, source hash and destination prerequisite
marker hashes. Compiled and reused destination markers have distinct kinds.
The original build must remain unchanged.

Durable evidence layout:

- `request.json`, `identity.json`, `source-plan.json`, `source-pins.json` describe
  the requested generation and all code, source and toolchain identities.
- `origin-index.json` maps every verified original metadata/receipt/evidence
  absolute path to its exact copied path and SHA256 under `origin-evidence/`.
  It separately records the required live original source/object identities.
- `coqdep.json` and `dependency-adjacency.json` link the new authoritative
  dependency command receipts and parsed results.
- `copies/<module>.json` records reuse lineage; `compiled/<module>.json` links
  either that copy record or a fresh compiler receipt and its prerequisite
  marker hashes.
- `evidence/` contains immutable guarded child-command attempts.
- `extension-result.json` is created once on success or failure. Partial files
  from a failed generation are preserved and never resumed or admitted as an
  origin by this version.

Immediately before and after kernel entry, the driver reverifies the origin,
all copied origin evidence, the complete toolchain inventory, original and
staged new sources, both new dependency receipts, every destination module and
its dependency-linked compiler/copy receipt. Each command also pins the driver,
frozen helpers and generation control files before/after execution. The final
recursive kernel check covers every requested target and its full closure,
including reused modules; its receipt and raw empty-assumption summary are
checked again before writing success.

An illustrative command, for a future independently reviewed source plan and
only after the coordinator assigns the compiler slot:

```sh
source verification/cloud/activate-linux.sh
python3 verification/cloud/rocq_extend.py \
  --origin-kernel-result /absolute/verified-fresh-build/kernel-result-EXACT.json \
  --origin-kernel-result-sha256 EXACT_REVIEWED_SHA256 \
  --origin-identity-sha256 SEPARATELY_REVIEWED_IDENTITY_SHA256 \
  --plan /absolute/reviewed-new-plan.json \
  --source-pins /absolute/reviewed-complete-source-pins.json \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build /absolute/fresh-extension-directory
```

This example is not an executed command. Version 1 keeps the existing 7-GiB
default reserve, 4-GiB general compile cap and 16-GiB recursive audit cap;
conservative per-task limits still need to fit the observed container headroom.
The existing runner is used unchanged. Tests use temporary synthetic objects and
a mocked runner; they neither touch the shared proof lock nor launch proof tools.

All execution and copy records retain `proof_acceptance=false` and
`full_port_complete=false`. A successful recursive check still requires an
independent result/source/correspondence audit before any accepted boundary or
count advances. The evidence is content-addressed and read-only by convention,
not cryptographic protection against someone rewriting the entire workspace.
