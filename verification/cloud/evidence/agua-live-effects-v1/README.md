# Worker effects for the ordered infer and whnf calls

Use this selection in place of the [earlier draft](../agua-worker-nanon-v1/README.md).
It retains all 3,711 entries. The three roots cover 3,811 modules and
47,377 imports. The [plan comparison](selection.log) matched 3,682 entries
to the [joint recursive request](../agua-rows-audit-v1/README.md)
and a further 72 to the [anonymous name audit](../x64-anonymous-v1/README.md).
The other 57 include the earlier twelve dependencies and all 45 new sources.
The [seven tests](plan-tests.log) and byte-for-byte delta round trip check
the plan. Reuse requires the real markers, objects and compiler receipts.

`AguaLPendingWorkerArithmetic` treats multiplication, power, shifts and
division, with separate inductions for the quotient and the moving
window. `AguaLPendingLiteralSites` handles the call sites for interning
literal slices. The new `AguaLPendingLiveEffects.both` connects these to
the two Effects obligations of a single ordered worker visit. It still
requires the input-slice cases of modulus and gcd, level children and
positive memo misses. It does not prove the source call simulation.
The installation and numeric x64 roots are unchanged.

Reconstruct the [plan](delta.json) in a new directory from the repository root.

```sh
p=verification/cloud/evidence
d="$p/agua-live-effects-v1"
python3 -B verification/cloud/rocq_plan_delta.py unpack \
  "$p/agua-elf-request-rows-v1/plan.json" "$d/inputs" "$d/delta.json" \
  --via "$p/agua-output-report-v1/delta.json"
```

All new sources are drafts. Compilation and recursive checking remain
pending. `full_port_complete=false`.
