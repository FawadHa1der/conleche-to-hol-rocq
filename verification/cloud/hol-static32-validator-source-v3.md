# Static32 completed-result auditor v3 candidate

V2 `fc01b1c8` remains preserved and rejected: its recursive directory listing
did not traverse nested directory symlinks. Although declared input bytes were
checked, an unlisted new descendant beneath a stable directory alias could
escape the inventory comparison. The independent diagnostic and additive
`hol-static32-validator-v2-rejection.json` preserve this finding.

The only production-code change from v2 to the separately named v3 auditor is
a fail-closed check rejecting any nested directory symlink encountered in an
inventory. Supplied root-directory aliases remain supported and bound to their
canonical identity, as do file symlinks with content and ancestor checks. All
mathematical, raw-resource, predecessor, receipt, terminal-rehash and report
binding checks are unchanged. The root separately reported that its metadata
inspection found no nested directory symlinks under the selected toolchain's
bin and lib directories; this candidate performed no native-path reads.

The preserved source harness passed 65 tests: 52 v3 auditor tests and the 13
frozen producer tests, with proof/native processes, locks, and all native-path
reads forbidden. New tests reject stable directory aliases with modified or
added descendants, aliases added after initial inventory, directory cycles,
and a linked toolchain package passed through the actual snapshot collector.
They also confirm that supplied root aliases and file symlinks remain usable
and that changed file-symlink target bytes fail the final check.

V3 still requires independent source review. It has no actual static32 proof
or replay acceptance. The terminal checks retain their finite, non-atomic
scope, and `full_port_complete` remains false.
