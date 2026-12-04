# Terminal ConAgua preservation preparation

This packet is source preparation only. It has not read the active ConAgua
source/build, worker output, runner attempt, selected native tools or output
logs. No actual request, archive, audit, terminal record or authorization is
created by this preparation. The preserver does not launch the producer,
strict auditor, Git, a compiler or any other process, and takes no lock.

`preserve_native_conagua_v1.py` adapts the completed ConLeche split archive
method and the later whole-generation inventory/readback method. The old
ConLeche manifest records 9,262 files and a 277,165,054-byte archive; it is not
evidence that Git metadata was included. This new contract explicitly describes
its broader staged-source/build scope and Git exclusion.

Before actual invocation, root must collect native session **2970**, establish
post-terminal absence of the runner's exact process group, and collect the
successful strict audit from frozen `review_native_conagua.py` SHA256
`d6822f2384f38d50c82b0cfd4e1c4ac2da865e3a7f455fbb20d65b0cd226798c`.
The source-only script cannot infer permission from elapsed time or a file
appearing. Root supplies an externally hashed specification only after these
facts are observed. Its authorization is an explicit coordinator attestation,
not a server signature or independent proof.

The three selected roots are fixed in the script:

- `/workspace/.proof-native/native-builds/v1/con-agua`: staged source, Kraken
  package, default build, traces, warnings and all generated artifacts.
- `/workspace/.proof-native/native-core-attempts/conagua-default-v1`: complete
  worker output, compiler wrapper, phase/artifact records and both raw logs.
- `/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99`:
  exact completed attempt, including receipt, request, resource samples,
  admission/final memory and raw command log according to the final receipt.

Every local `.git` node is inventoried by identity and, for regular files,
SHA256; its contents are excluded from the archive payload. Directory aliases
are never traversed. External storage named by a `.git` pointer or symlink is
not followed or claimed preserved. This avoids copying credential-bearing Git
configuration. Git contents are not printed. Source inventories, pinned commits
and the already completed strict audit remain the source-provenance anchors.
There is no claim of a byte-complete Git archive. A non-Git tree alias escaping
the selected trees fails closed for separate review; no external target is
silently omitted from a claimed complete artifact tree.

Root must provide a JSON specification with exactly these top-level keys:

| Key | Required value |
| --- | --- |
| `schema` | `native_conagua_terminal_preservation_request_v1` |
| `authorization` | `root_authorized_readonly_after_collected_terminal_group_absent_and_strict_audit` |
| `preserver_sha256` | Explicit reviewed SHA256 of this new script |
| `references` | The ten anchored records listed below |
| `extra_controls` | Absolute lexical file paths mapped to SHA256 for additional source reviews, audit execution records and source-preparation controls |
| `output_directory` | `/workspace/conleche-to-hol-rocq/verification/cloud/evidence/native-conagua-default-actual-preservation-v1` |
| `proof_acceptance` | `false` |
| `full_port_complete` | `false` |

Each `references` entry has exactly `path` and lowercase `sha256`:

1. `outer_collection`: raw collected tool response, with
   `arguments.session_id = 2970`, integer `tool_result.exit_code = 0`, and
   `tool_result.output` decoding to the exact outer outcome.
2. `outer_outcome`: the finished original launch-wrapper result, with its
   unchanged argv, finished timestamp and outer log path.
3. `preflight`: original launch preflight, with exact same command argv.
4. `group_absence`: a new root observation record with schema
   `native_conagua_post_terminal_group_absence_v1`, the exact receipt reference,
   the full original receipt `leader` object, timezone-qualified `started_utc`
   and `finished_utc`, and raw `observations`, `members`, `errors` and
   `disappeared` arrays. It must start after the outer outcome finished, have no
   members/errors, and contain no observation in the original leader's pgrp.
   The actual scan must bind pid, pgrp and start_ticks; it is separate from exit
   collection. Never invent a PID or observation.
5. `strict_audit`: the frozen auditor's terminal report, matching exact receipt,
   phase and artifact SHA256 anchors. Warning-review-pending status is preserved
   as such; preservation does not convert warnings into acceptance.
6. `strict_audit_collection`: collected exit-zero tool result; its stdout JSON
   must contain `path` and `sha256` matching the exact strict audit report.
7. `receipt`: exact canonical runner `receipt.json` below the fixed attempt.
8. `phase`: fixed worker output `phase.json`.
9. `artifacts`: fixed worker output `artifacts.json`.
10. `outer_log`: unchanged raw wrapper log named by the outer outcome.

The script additionally binds and archives the frozen launch plan, original
plan, worker review, all declared launch input and review files, the actual
receipt input files, original launch source, auditor/common auditor and
evidence helper. Ordinary input-file symlinks retain their lexical identities
and separately copied target bytes. All strict terminal references require
regular leaves. `extra_controls` must include the final strict-audit execution
and collection context, any root/peer bounded review available at freeze time,
and this preparation's source/test/checklist/review metadata. Later reviews can
bind the frozen archive one-way without changing it.

The selected multi-gigabyte Lean distribution and unrelated generations are
not copied. Its exact compressed inventory, installation receipt, original
input references and strict-audit result are copied. No tool distribution is
read recursively by this preserver.

Actual invocation, only after root authorizes the terminal packet:

```text
python3 -B verification/cloud/preserve_native_conagua_v1.py \
  --specification ABSOLUTE_NEW_SPEC_PATH \
  --specification-sha256 EXACT_REVIEWED_SPEC_SHA256
```

The script creates a new destination exclusively; no resume or overwrite. It
inventories all selected nodes and controls, writes an immutable before map,
streams a level-1 gzip/PAX tar without dereferencing symlinks, and streams every
archive member back. It checks exact payload membership, all regular bytes,
hardlink targets, modes, owners, mtimes and symlink targets. It then requires an
identical original inventory, including file identities, source/build entry
sets, aliases and ancestor bindings. Reads may update atime, which is excluded;
external ancestor directory times and link counts are excluded because unrelated
sibling work can continue. Input-tree directory identity/metadata remains exact.

If the archive exceeds **100,000,000 bytes**, the script retains it unchanged
and creates ordered parts of at most **64 MiB**. A separate split manifest
records offsets, sizes and hashes; streaming concatenation must equal the
whole archive's exact hash and byte count. A local `.gitignore` excludes only
`/whole-native-generation.tar.gz`, leaving all parts and metadata committable.
The originals are rechecked once more after splitting, before publication.

Any failure preserves the new partial archival evidence for diagnosis and does
not edit/delete original sources or artifacts. The manifest records finite
observations, not an atomic filesystem snapshot, independent build acceptance,
fixture coverage, ABI/ISA correspondence or full-port completion.

Validation is isolated under temporary directories. The tests deny real
process/lock use and byte reads outside the temporary fixtures and the preserver
source. They cover terminal gates, raw receipt/log drift, alias/special-node
handling, Git payload exclusion, late input mutation, full streaming roundtrip,
exclusive destination and split reconstruction. No actual terminal request is
included in this source packet.
