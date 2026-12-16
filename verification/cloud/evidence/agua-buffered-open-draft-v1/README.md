# Source obligations on the actual buffered x64 path

This third draft follows the [prepared-heap adapter](../agua-open-install-draft-v1/README.md).
The three patches applied together in a temporary source tree. No Rocq
result is claimed. The grouped targets close over 6,142 modules. Of these,
346 are new or would require revalidation against the ordered audit by a
simple transitive source comparison. The real Linux runner checks receipts
and dependency object digests individually.

* `AguaLELFOrderedCheck.ordered` uses the completed pending phases alone.
  The earlier fixed-address acceptance theorems retain their statements.
* `AguaLELFLoadedSource.completed` asks for effects at reached persistent
  pushes, installation steps, and the current ordered call correspondence.
  Previous workers use their concrete scratch reset histories. Only queues
  with more than one item need the three low-tier slice bounds. The result
  remains conditional on a successful source installation.
* `AguaLELFBufferedSource.from_image` applies the same implication to the
  request reached by the serial fallback, including the checker, print
  dispatch, modeled return and saved caller words on that execution.

The modeled mapper on the buffered path rounds the candidate base up to
a page boundary, then rounds up again after the region size and input.
For the two-byte example the region starts at 6,253,479,227,392. The
ABI length remains 6,253,472,382,992. The old generic two-choice example
retains its separate placement rule. These statements do not establish
Linux service behavior, a rounded physical reservation, an external
write, process exit or the parallel path.

After applying the two predecessors in order, verify both hashes from
`draft.json` and run the following from the repository root.

```sh
xz -dc verification/cloud/evidence/agua-buffered-open-draft-v1/pending.patch.xz | git apply --check --whitespace=error -
xz -dc verification/cloud/evidence/agua-buffered-open-draft-v1/pending.patch.xz | git apply --whitespace=error -
```

Regenerate plans before compiling. Keep `full_port_complete=false`.
