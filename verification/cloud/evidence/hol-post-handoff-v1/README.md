# Preparing one replay of HOL rows 198–286

The [source preview](plan-preview.json) and [separate recipe review](independent-preview.json)
agree on 89 unchanged mathematical files, 321 exports, 29 declarations
and 83 commands. This extends the [reviewed row 197](../hol-rows-167-197-v1/README.md).
The first four direct exports occur in this batch. The next row
introduces definitions with multiple generated type variables. Check
their actual parsing before extending the observer.

The [runner](../../hol_knot_post.py) reconstructs each predecessor once
per preparation and retains all earlier receipts and all 215 object pairs.
The bootstrap still runs every initializer. The [observer](../../hol_knot_post_pins.py)
compares the earlier protocol as it reads the two logs and validates
both terminal states. It checks every abbreviation snapshot and uses
the same HOL term and registration checks as the pin replay. Each
command retains the 1 GiB RSS limit, 7 GiB memory reserve and 8 GiB
free disk check.

The [independent reviewer](../hol-rows-198-286-v1/review.py) checked
all 25 predecessor receipts offline. It predicts 4,053 final inputs
and 734 registered units. Its plan, observer and bootstrap digests
are in the preview. The [57 runner tests](tests.log) and [four independent
review tests](independent-tests.log) cover altered commands, inputs,
unit order, event boundaries, type renaming and theorem tampering.

To reproduce the previews from the checkout root, use

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_knot_post.py --build /workspace/.proof-native/hol-post-preview-198-286
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/evidence/hol-rows-198-286-v1/review.py --offline
```

The second preview needs the reviewed live predecessors. Run the
[recorded procedure](../hol-rows-198-286-v1/README.md) to attempt
execution only after the active kernel run. The previews give no
additional replay credit. `proof_acceptance=false`, `full_port_complete=false`.
