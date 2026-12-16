# Prepare cache, beta and native-reduction proofs together

The [diagnostic](../../diagnose_hol_cache_native.py) prepares all
23 target proofs in rows 111–113 together with 93 prerequisites and
one finite-set module. Use one compiler and one HOL process to locate
the first unfinished proof or search. The [preview](preview.log)
places 482 markers in seven units. No compiler ran for this preview.

The target core lacks MEM_REVERSE. The extension stages a tactic-only
repair for row 115. It proves the ALL property for a reversed list by
induction within the theorem. This leaves the archived provider intact.
The script checks both hashes and requires the inverse to reconstruct
the original bytes. The [extension preview](next-preflight.json)
rechecked the prior result and selected the 56 sources through row
166. It has 320 exports and 154 declaration bodies.

[All 41 tests](tests.log) passed, including the real finite-set trace
mutation cases. From the checkout root, use

```sh
python3 -B verification/cloud/diagnose_hol_cache_native.py --trace
python3 -B verification/cloud/hol_knot_extension.py --build /workspace/.proof-native/hol-linux-knot-111-166-v1 --predecessor /workspace/.proof-native/hol-linux-knot-65-110-v9 --result-sha256 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9
```

To repeat the tests, use a shell with the pinned source archive
available and run

```sh
set -e
s=verification/cloud/evidence/hol-set-audit-trials-v1
sha256sum -c "$s/diagnostics.tar.gz.sha256"
export HOL_SET_AUDIT_LOG=$(mktemp /tmp/hol-set-trial.XXXXXXXX)
tar -xOzf "$s/diagnostics.tar.gz" hol-set-audit-diagnostics/tmpyf6enj7q/evidence/20261214T203136-0c669e7af4694925ab792b150ff9d28e/command.log > "$HOL_SET_AUDIT_LOG"
cd verification/cloud
python3 -B -m unittest -v test_hol_cache_native test_hol_knot_extension test_hol_knot test_hol_set_sources test_hol_set_audit
```

Add `--execute` to the diagnostic for the isolated proof attempt.
The staged tactic and the component extension still need HOL replay
and registration checks. The accepted prefix stays at 451 sources.
`full_port_complete=false`.
