# Recover earlier decoder files

The [manifest](manifest.json) indexes 566 command request and receipt
files and the runtime log for the [failed v2 decoder](../hol-rows-716-1001-v2/README.md).
All 1,289,731,921 bytes are already preserved in its published archive
in commit `d73928adf`. Keep the archive and its pinned Git history.
The failed runtime request, receipt, samples, staged files and result
remain in the build. The terminal failure stands.

The [tool](../../hol_decoder_cold.py) checks all 5,001 archive members,
all 284 commands and the staged files. The [13 tests](tests.log)
include interruption, corruption and no-clobber exercises. A separate
invocation of the plan mode matched the manifest byte for byte.

For a full historical inspection, recover the working copies first.
Use an idle worker with at least 1.3 GB available and 567 free inodes.
Run from the repository root. Check the dry count before applying.

```sh
tool=verification/cloud/hol_decoder_cold.py
pin=065e456df588e0e70c8b0d2f85f0cb4ea649f4229abd058f0ff4519ec759cffc
python3 -B "$tool" verify --sha256 "$pin"
python3 -B "$tool" restore --sha256 "$pin"
python3 -B "$tool" restore --sha256 "$pin" --apply
python3 -B "$tool" verify --sha256 "$pin"
```

Expect 567 live files after restoration. The helper stages missing
copies, checks their bytes before publication and refuses replacement.
For retirement of the verified duplicates, use `retire` in place of
`restore` and expect zero remaining copies. Either operation also
validates the retained files. Inodes and change times may differ.

`proof_acceptance=false`, `full_port_complete=false`.

Commit `da810f4ed` published the recovery manifest before retirement.
The [dry check](dry-retire.json) and [applied change](retired.json)
agreed on 567 copies. [Verification](post-verify.json) found no
remaining duplicates. The [restore preview](post-restore.json)
recovered the original inventory and byte count without writing.
