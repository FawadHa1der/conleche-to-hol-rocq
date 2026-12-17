# Reversible storage of superseded compiler copies

The [index](index.json) binds 61,315 reused compiler objects across
15 older compile-only diagnostics to byte-identical members of the
[7,117-library audit](../agua-worker-reader-audit-v1/README.md).
Keep the live audit intact. The tool checks the source and object
hashes against the successful kernel receipt and compares both
objects. All command inputs, original outputs, archived evidence,
current compiler origins and kernel directories stay in place.
This can save 3,559,177,156 bytes of file content without hard links.

The proof lock covers the preflight and updates. Run the following
before using any retired build directly or checking all its live paths.
Omit `--only BUILD` for all 15, or substitute the original directory
name for BUILD. [Tests](test.log) exercise interruption, restoration,
substitution, metadata, alias and active-lock rejection.

```sh
python3 -B verification/cloud/rocq_superseded_copies.py restore --sha256 b0a72eb8ff7628cfc7eabe8b8ad437108d3b3a2f28f3761b881eb63de5560633 --only BUILD --apply
```

This index confers no proof credit. `full_port_complete=false`.

## Measured recovery

The live trial [retired](sample-retire-tool.json) and
[restored](sample-restore-tool.json) all 2,064 duplicate objects
of agua-pending-ind-residual-v1, totaling 168,165,190 bytes. The
[full dry run](retire-dry-tool.json) then confirmed every original
object was present. The [completed operation](retire-tool.json)
matched the planned 61,315 copies across all 15 directories.
Free workspace space reached [11,421,442,048 bytes](after.log).
