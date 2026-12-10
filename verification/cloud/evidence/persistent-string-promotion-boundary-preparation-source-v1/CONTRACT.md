# Physical boundary capture and full preparation runner

This source-only packet performs no actual capture or preparation. Its fixtures
use small disposable fictional files, mocked metadata, and the real frozen V3
`prepare` function only to reject an empty fictional binding. They do not stand
in for actual preparation acceptance. No selected binding or bound input bytes
were read during development.

The runtime source is fixed to the root-selected draft binding SHA256
`4b3d9b5975b47d3fd8fbdeda3875a2437f2a0de7cefe9fda94e4ce1c695d58a3`,
materializer V3 source SHA256
`723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f`,
and its separate root source review SHA256
`a6435cd8cd4d2552de6d0a7116653e23bad7d2c99e54789df87211d86cec6cb5`.
The binding is a seventeen-field root declaration containing exactly 2,808
canonical input leaves totaling 1,321,351,301 bytes. The actual runtime must
verify those counts and all bytes; source constants are not an observation.

The checked-source command template has nine arguments. It uses the existing
isolated selected-Python exact-buffer loader, then passes source SHA and root
request SHA to the runner. The fixed root request is
`persistent-string-promotion-boundary-preparation-root-disposition-v1.json`.
Its ten fields are schema, issuer, issued_utc, source, binding, materializer,
materializer_root_source_review, runner_root_source_review, proof_acceptance
and full_port_complete. The three production source/binding descriptors are
fixed, and the runner source review must pin this runner, V3 source and V3 root
review. Both source reviews must be root clearances with false proof/full flags.

Request time is provenance, not fresh scheduling admission. Its UTC timestamp
must be at or after both bound root source-clearance `recorded_utc` timestamps
and the binding's `recorded_utc`, and at or before actual runner start. There is
no TTL. This runner makes no current absence, resource or serial-job assertion;
downstream scan/gate freshness remains a separate obligation.

The attempt directory
`evidence/persistent-string-promotion-boundary-preparation-v1` is created
exclusively and never reused. The fixed output generation
`evidence/persistent-string-promotion-boundary-bindings-v8` must be unoccupied.
The initial self-source verification is retained separately; self metadata is
reread after attempt-directory creation so that expected parent directory link
changes cannot invalidate the final source identity check.

Every input path is canonical, within the fixed allowed root domains, and a
single-link regular file with real canonical ancestors. Actual input_refs never
resolve a lexical alias into a canonical entry; the only allowed external Python
entry is the selected canonical `python3.12` and its fixed hash. The V3 pure
adapter's known lexical alias does not authorize a physical alias observation.
Leaf identities include mode, uid, gid, device, inode, link count, size, mtime_ns
and ctime_ns. Ancestor identities include mode, device, inode and link count.

Before any bound input content is read, the complete inventory is checked
against 8,192-file, 256 MiB per-leaf and 2 GiB total caps and the exact selected
count/byte census. Reads use O_NOFOLLOW/O_NONBLOCK, compare opened identity,
read exactly the preflight size without an over-cap probe, and check opened,
path and ancestor identities again. The first complete pass retains every
original leaf, including opaque logs, Python and ordered parts. Nothing is
skipped because a pure validator would not inspect its contents. Each complete
or failed read is durably journaled with its observed bytes/hash and identities.

The checked V3 source buffer is compiled unchanged under a non-main name, and
its production `module['prepare'](binding,buffers)` is called exactly once with
the complete original binding and buffers. There are no spies, monkeypatches,
replacement validators or calls to `materialize`. The full seven-part return
must contain the exact fourteen-field preparation result with all original
false authority/physical-observation flags. The returned complete_input_refs
must be the original map plus only the exact generated history reference.
History bytes must match its returned descriptor. No leader/control sorting,
reconstruction or rewriting of the returned result occurs.

After full preparation returns, every original input is reread completely in a
separate streaming pass without retention, using the original inventory
identities. Every original identity and every captured control/source metadata
identity is checked once more after all rereads. Only then are the unmodified
returned history and preparation result written exclusively to the fixed
generation, with `json.dumps(sort_keys=True, indent=2, allow_nan=False)` plus one
newline. A partial output write leaves a failed occupied generation; it is not
called a successful preparation, cleaned up, overwritten or reused.

The attempt retains source arguments, declared input map, physical inventory,
first/second pass journals, completed first-pass checked map, metadata captures,
and a final outcome. The journals and metadata/output files have descriptors
in the outcome. Partial-read observations and full exception traces are kept.
Owned outputs are exclusive. Failure before attempt ownership prints an error
without modifying an existing generation. Failure after ownership retains its
attempt; persistence failure is printed as an additional error and forces a
nonzero return and `fixed_outputs_complete=false`.

On success the complete stdout is exactly the persisted outcome encoded as
compact sorted JSON with one newline. The successful outcome has twenty fields
listed in `terminal-collection-contract.json`. It has counts of 2,808 for both
full passes and final identity checks, captured byte count 1,321,351,301,
full_production_prepare_returned=true and fixed_outputs_complete=true. These
are runner observations; root must independently inspect the complete actual
tool terminal, fixed inputs/outputs, and full preparation evidence before
asserting actual preparation acceptance. No root acceptance is inferred here.

The complete root tool collection has the existing eleven-field start/all-polls/
terminal shape, with schema
`persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1`.
An actual reviewer must derive the expected argv from this reviewed command
template and the actual root request hash. It must not trust the collected
command as its own expected command. Schema-only adaptation to the unchanged
complete post `validate_collection` is permitted; the collector's printed and
persisted compact envelope uses that validator's canonical stdout convention.

Author checks: 45 passed (11 positive, 34 refusal). The earlier 38-check source
attempt is preserved. No actual bound-data capture, process/resource scan,
lock, command child, compiler, archive parser, gate issuance or Git operation
occurred. `proof_acceptance=false` and `full_port_complete=false` remain fixed.
