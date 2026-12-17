# Recover disk space in the Cloud checkout

The [selection](rules.txt) excludes exactly 115 large historical Rocq
logs and 25 parts of a preserved native failure from the working tree.
All 4,838,752,464 bytes remain in the Git object store and in the pushed
branch. No files are removed from Git. The split archive manifest,
individual hashes, interruption records, current proof inputs and
current compiler origins stay available. These rules are local to
this checkout. Do not enable them as a default for new environments.

The [read-only verifier](verify.py) compares the pinned commit,
current HEAD, index, working files and Git blobs, with lazy fetching
disabled. It checks the concatenated archive hash independently
against its split manifest and checks the exact rule result against
every indexed path. The [reference scan](references.log) found no
matches in the inspected live top-level build inventories or command
records. It does not cover every historical reader. [Two fixture runs](test.log)
exercised exclusion and restoration and kept unrelated files intact.

## Restore before historical review or a full checkout audit

When the checkout is sparse, first check that the [rules](rules.txt)
are the active rules and there is room for the full selection.
Allow at least 5 GB in addition to the space required by future builds.
Run at the repository root with Git writers and proof jobs idle.

```sh
set -eu
export GIT_NO_LAZY_FETCH=1
d=verification/cloud/evidence/historical-checkout-v1
python3 -B "$d/verify.py" --sparse
git sparse-checkout disable
python3 -B "$d/verify.py"
```

For a single historical path, `git show HEAD:verification/logs/rocq-general-stage-timing.log`
is an example of reading the original bytes directly. Restore all paths
before reassembling the native failure archive or invoking historical
readers that expect local files.

## Review before using the selection

Run `bash verification/cloud/evidence/historical-checkout-v1/test-sparse.sh`
to check the behavior on a temporary fixture. Verify a full checkout
with `verify.py` before applying the rules. Preserve the hash report
outside the selected paths. Use the existing proof lock while changing
the checkout, with no other Git writers or storage work. Require no
tracked or staged edits, then run

```sh
set -eu
export GIT_NO_LAZY_FETCH=1
d=verification/cloud/evidence/historical-checkout-v1
git sparse-checkout set --no-cone --no-sparse-index --stdin < "$d/rules.txt"
python3 -B "$d/verify.py" --sparse
```

The complete per-file SHA-256 map must be identical before and after.
This operation provides no proof credit. `full_port_complete=false`.

## Measured result on this instance

The full [preflight](before.json) and [Git object review](after.json)
matched all 140 files. [Available disk](after-space.log) increased by
4,838,932,480 bytes to 13,476,057,088 bytes. The working tree uses
the exact 141-line non-cone rule file. Git holds all bytes on this
instance and in the pushed history. Use the restore procedure above
before running affected historical checks or a full checkout audit.
