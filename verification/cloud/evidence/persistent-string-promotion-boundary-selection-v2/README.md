# Finite actual input-selection draft

The exact 17-field draft is `attempt01/boundary-bindings.draft.json`. It is a
root-reviewable selection, not an issued gate or an accepted prepare result.
`attempt01/capsule-draft.json` links the coverage, metadata and deferred-byte
inventories. No prepare(), materialize(), compiler, job, live scan, lock or
resource-admission operation was run.

The draft selects 2,808 canonical paths. Metadata-only lstat/stat/realpath checks
observed 1,321,351,301 bytes in total, leaving 826,132,347 bytes below the unchanged
2 GiB cap. Every selected leaf is below 256 MiB; all are ordinary single-link
files at their declared canonical paths. These observations establish sizes and
path metadata only. Root must hash and capture the actual bytes after the V3
adapter is independently cleared.

There are 2,046 hash-verified source/metadata inputs and 762 deferred source,
payload, binary and opaque-log inputs. The current successful archive is selected
as a whole 150,222,118-byte leaf. Its three exact decoder parts are also retained
as selected leaves; they do not replace the whole archive. The old 290,140,226-byte
main-failure archive is a historical descriptor, not a raw input required by the
unchanged V6 predicates. Historical source labels are preserved separately where
the later mandatory source review selects different bytes at the same path.

The only post-disposition jobs are archive 72360 and decoder 87689. Their control
PIDs extend the fixed auditor's 16-PID baseline to 20. The collected precommand
failure 804e7a is bound through its separate root disposition and eleven controls,
and is not fabricated as a command history job. The old root29 disposition,
20-field full absence, and 13-field projection remain unchanged.

The exact native-plan/receipt alias counterexample is retained in
`attempt01/alias-counterexample-v1.json`. The original plan names python3; its
actual receipt records canonical python3.12 with the same digest. The selected
input map contains only python3.12. Frozen V2 cannot replay that alias callsite;
a reviewed snapshot-view successor is required. No binary bytes or alias were
opened for the counterexample.

The 22-map static coverage report does not claim dynamic full-validator closure.
Only root's actual full prepare run can establish that. The later fresh absence,
independent actual boundary review, explicit one-shot issuance and unchanged V8
guard remain separate requirements.

The content-addressed metadata cache is retained on this Cloud disk as supporting
read evidence. It contains copies of already selected metadata, is ignored by
Git, and is excluded from the compact manifest. The verified metadata inventory
records original paths, exact hashes, byte counts and cache paths. Do not add the
cache wholesale to a commit. Original records were not modified.

All acceptance flags remain false; full_port_complete=false.
