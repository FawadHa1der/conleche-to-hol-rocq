# Cached binders, projection and inference dispatch

The [isolated replay](review.json) checks 226 selected statements in
order, including prerequisites shared with the earlier application
and binder trials. The changes cover two proofs in
[source_cached_binder_simulation.ml](../../../../hol-light/source_cached_binder_simulation.ml)
and eight in [source_cached_inference_simulation.ml](../../../../hol-light/source_cached_inference_simulation.ml).
The new tactics use the cached runs to obtain the intermediate states and
pass the fuel witnesses to the corresponding pure calls. Neither theorem
statements nor the definitions of the two evaluators changed.

The first run, dispatch2, passed 224 statements before a tactic count
mismatch in SOURCE_CACHED_FULL_INFERENCE_BODY. The second establishes
the grade equality once before splitting into constructors. Both the
full and inference-only cases then passed. The two final memo theorems
still need the combined replay.

The [trial archive](trials.tar.gz) retains both scripts, all inputs,
command logs, receipts, resource samples and tool returns. Check the
packet from this directory with the following commands.

```sh
sha256sum -c trials.tar.gz.sha256
python3 -B archive_grade_trials.py --verify . | cmp - review.json
python3 -B regenerate.py | cmp - regenerate.log
```

The [successful script](regenerate.log) regenerates byte for byte from
the integrated files. The inverse edits recover the pinned originals.
The [15 fixture tests](tests.log) passed. The [preflight](preflight.log)
identified 46 sources, 288 exports, 102 declarations, four types and 53
commands. Combined replay and registration review are separate checks.
No prefix credit is added here. `full_port_complete=false`.
