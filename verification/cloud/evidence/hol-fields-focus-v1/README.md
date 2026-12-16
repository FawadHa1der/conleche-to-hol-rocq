# Focused HOL checks for prefix entries, field frames and fuel

This [diagnostic](diagnose_fields.py) selects 14 proof bodies in rows
146–149 and 152. It includes 108 prerequisite proofs, shares identical
declarations, and emits 608 ordered events. The [candidate archive](drafts.tar.gz)
contains the five selected files and six more staged candidates for the
later full replay. Verify the [archive digest](drafts.tar.gz.sha256)
before restoring to a fresh directory. These drafts do not replace any
upstream or registered source.

The [source tests](tests.log) and [candidate preview](source-check.log)
check the exact theorem statements, non-tactic bytes, full staged source
hashes, dependency guards, selected exports, additional compiler opens,
and the pinned prerequisite selection. Row 152 uses a tactic helper
whose definition depends on the first theorem in the row. The diagnostic
places its original body locally in each of three guarded uses, making
the dependency on that first result explicit. The complete replay must
load the original helper in order. Ten other proofs in these five units
are outside the selection. It introduces no substitutes for them.

Use the original paths under `/workspace/.proof-native`. Restore these
two Python files under `hol-fields-next`, the candidate directories from
the archive, the earlier [walk diagnostic](../hol-walk-focus-v1/README.md)
and its prerequisites. Run from the repository root.

```sh
export PYTHONPATH="$PWD/verification/cloud"
n=/workspace/.proof-native
python3 -B "$n/hol-fields-next/test_fields.py" -v
python3 -B "$n/hol-fields-next/diagnose_fields.py" --case all \
  --candidates "$n/hol-walk-145" --candidates "$n/hol-guard-151"
```

The second command also checks the complete trial runtime inputs.
Use `--execute` separately for a supervised run. No HOL command or
acceptance is claimed here. The registry remains at row 110.
`full_port_complete=false`.
