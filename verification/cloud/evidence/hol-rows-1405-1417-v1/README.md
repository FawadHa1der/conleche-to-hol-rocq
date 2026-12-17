# Check the 13 remaining callback sources after row 1404

The [driver](../../hol_knot_final_schedule.py) and [independent reviewer](review.py)
agree on [24 fields](compare.log) in this source-only preview.
The [observer](../../hol_knot_final_segment.py) must check 77 original
quotations and 67 declarations. These include 19 recursive definitions.
The proposed extension adds 71 constants, 69 basic definitions and one
type with two witnesses. Check the six different selectors in their
original positions, including fields with the same type.

The [27 driver tests](runner-tests.log) and [14 independent tests](tests.log)
cover source selection, simulated registry events and tampering.
A coordinated mutation that changes the selector body, the expected
equation and its observed equation still fails the positional test.
Synthetic logs provide no proof evidence.

Reproduce from the repository root with these commands.

```sh
export PYTHONPATH=verification/cloud
d=verification/cloud/evidence/hol-rows-1405-1417-v1
python3 -B verification/cloud/hol_knot_final_schedule.py
python3 -B "$d/review.py" --offline
python3 -B -m unittest -v test_hol_knot_final_schedule test_hol_knot_final_segment test_hol_knot_final
python3 -B -m unittest discover -s "$d" -v
```

For this standalone recipe keep `RESULT1404` and `REV1404` unset until
[the row 1404 replay](../hol-rows-1393-1404-v3/README.md), reconstruction
and independent review succeed. Bind both actual digests in the driver
and reviewer before using the [exit monitor](../../hol_final_schedule_exit.py).
Check the entire replay, including all 16 abbreviation snapshots,
six inherited predicates and every declaration. No live registration
is claimed. `proof_acceptance=false` and `full_port_complete=false`.
