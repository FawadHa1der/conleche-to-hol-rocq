# Preparation for the independent HOL Light review of rows 287–355

The [component reviewer](review.py) compares the predecessor chain,
bootstrap, registration events, runtime and command evidence. It decodes
the two original operation equations independently and checks every
binder, application and the registered primitive bodies. The [source
check](offline.json) covers row 287. The [full source recipe](recipe.json)
matched the [runner preview](../hol-nat-runner-v1/preview.json) byte for
byte including the observer, plan and continuation digests. Neither
selection establishes the actual row 286 registration. Seven [fixture
tests](tests.log) passed.

Reproduce these checks from this directory.

```sh
python3 -B review.py --offline
python3 -B recipe.py
python3 -B -m unittest -v test_review
```

Keep RESULT286 and REV286 unset until a complete predecessor replay
and review. Install the same two verified digests here and in
[the runner](../../hol_knot_nat.py), checking the predecessor path.
Preserve the real monitored launch, exit, log and archive. Use the
runner's reconstruction mode to save checked-replay.json, then run
the review from the checkout root under the same interpreter.

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/evidence/hol-rows-287-355-v1/review.py --last 355 --version 1
```

No new replay credit. `proof_acceptance=false`, `full_port_complete=false`.
