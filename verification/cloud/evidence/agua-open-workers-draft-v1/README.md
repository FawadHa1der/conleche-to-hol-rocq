# Worker visits with scratch open

**Draft only.** The ordered audit is running against its original sources.
The old worker theorem is conditional. A successful visit starts after
`scratch_enter`, with the live flag set. The old constructed level history
requires the flag cleared. See the separate
[conflict lemma](../../../../rocq/AguaLPendingGraphConflict.v). Auditing
a conditional theorem cannot supply its antecedent.

This patch keeps the closed invariant for initialization, propagates the
level and name store invariants through the open worker, and adds an
adapter from installation and earlier visits. `Installed`, graph growth
for previous calls and the semantic correspondence of the present call
still need proofs. The patch does not assert those facts.

The patch applies cleanly to the base in `draft.json`. A temporary tree
with all 52 files has a provisional closure of 5,957 modules for the two
listed targets. All edits lie in the closure. The dependency graph marks
1,079 modules for compilation or revalidation against the ordered audit.
The Linux runner determines actual reuse from the verified origins.

After the ordered audit and the first open-graph compile have closed,
apply from the repository root, then rebuild with new input pins.

```sh
d=verification/cloud/evidence/agua-open-workers-draft-v1
xz -dc "$d/pending.patch.xz" | git apply --check --whitespace=error -
xz -dc "$d/pending.patch.xz" | git apply --whitespace=error -
```

No compiler or kernel result is claimed here. `full_port_complete=false`.
