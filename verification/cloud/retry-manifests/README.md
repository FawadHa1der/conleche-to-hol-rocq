# Reversible compaction for failed Linux Rocq retries

Use this tool only outside proof jobs and without other writers to the build
or recovery directories. The cache remains local to this Cloud workspace.
It does not accept proofs or replace the published diagnostic archives.

Review the closed, failed, compile-only retries in a batch before saving.
Exclude active builds, needed compiler origins and retries covered by another
batch. The manifest is a JSON object mapping each build name to the lowercase
SHA256 of its published `build.retry.xz`. Each reviewed file is named
`<sha256-of-exact-file-bytes>.json` in this directory. Retain the trusted
digest separately. Future groups use new manifest files with no driver edits.

The first group covers `agua-concrete-return-v1`, `agua-open-combined-v1` and
`agua-pin-calls-v1` through `v3`. Run the following from the repository root.

```sh
driver=verification/cloud/rocq_startup_copies.py
manifest=e57281b463f0c9542b72ee6facd71b0745540f45d9c668161260f4ada1b4b1fb
python3 "$driver" save --manifest-sha256 "$manifest"
```

Record the printed index SHA256 alongside the manifest digest and generation.
The default generation is 1. After an interrupted save, use a fresh positive
`--generation` for the save and every subsequent command. Preserve the cache
directory and both digests until all originals are restored.

```sh
index='<trusted index SHA256 printed by save>'
python3 "$driver" compact --manifest-sha256 "$manifest" --index-sha256 "$index"
python3 "$driver" check --manifest-sha256 "$manifest" --index-sha256 "$index"
```

Compaction runs a full preflight first. Every receipt input and expected
output is protected, including failed commands. A failed preflight leaves
source objects untouched. An interruption during removal can leave a
partially compacted tree. Use the same saved index to restore the copies,
including their modes, timestamps and original bytes, before a build needs
this retry as an origin.

```sh
python3 "$driver" restore --manifest-sha256 "$manifest" --index-sha256 "$index"
```
