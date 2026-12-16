# Carry the prepared heap into the open-worker theorem

Draft only. This second patch follows the [open-worker migration](../agua-open-workers-draft-v1/README.md).
Both patches were applied in an isolated source tree. The previous migration
is still absent from the live ordered audit and this patch has no proof credit.

The proposed variants of the existing preparation theorems retain `Resources`
at the very same base heap. The installation proof then uses the pin traversal,
ordered fold and compact step. The open checker target uses those resources
and derives the four workspace layout facts from the pending calls. It still
needs the persistent push and installation site proofs, earlier visits and
the correspondence of current calls.

The temporary tree closed over 6,019 modules for `AguaLELFOpenCheck`.
All five changed files are in this closure. With repository paths normalized
to match the live tree, 282 modules are new, changed or transitively depend
on a change relative to the 6,002-module audit. This compares *both* patches
and includes previously unaudited source files. It is not a compilation count.
The earlier estimate of 1,079 used absolute paths for the four generated
sources in the repository evidence directory. Their content did not change.

After closing the original audit and the startup compile, apply the first
patch, then this one from the repository root. Check both digests in
`draft.json`. Regenerate the plan and run the normal supervised compiler
before interpreting any claims.

```sh
xz -dc verification/cloud/evidence/agua-open-install-draft-v1/pending.patch.xz | git apply --check --whitespace=error -
xz -dc verification/cloud/evidence/agua-open-install-draft-v1/pending.patch.xz | git apply --whitespace=error -
```
