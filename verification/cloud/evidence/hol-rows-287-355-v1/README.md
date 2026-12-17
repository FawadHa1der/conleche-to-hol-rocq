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

## Reviewed predecessor

The actual [row 286 replay](../hol-rows-198-286-v1/README.md) and
independent review now supply both hashes. The [35 runner tests](pinned-tests.log)
and [seven review tests](pinned-review-tests.log) passed after pinning.
The offline recipe and row 287 observer did not change. The checked
driver hash allows only the two substitutions in the original source.

Validate the live predecessor recipe first, using a fresh destination
and the unmodified disk and memory reserves. The following execution
command requires the four original builds and an unused build path.

```sh
exec /opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_nat_exit.py verification/cloud/hol_knot_nat.py --build /workspace/.proof-native/hol-rows-287-355-v1 --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d --through197 /workspace/.proof-native/hol-rows-167-197-v1 cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42 --through286 /workspace/.proof-native/hol-rows-198-286-v1 393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997 --review-sha256 f8637596fc496b45974422ce1f9b0b02519484aee84f5c1fd14484c96c0ee418 --last 355 --execute
```

## Live runtime

The [preview](preview.json) matched the source selection and verified
all four predecessors. The [launch record](launch-tool-return.json)
and [saved prefix](driver-prefix.gz) cover the first 54 compiler
commands, link and object inventory check. The [request](request.gz)
has 4,552 inputs. The [admission record](admission.gz) matches
the [same runtime attempt](inspect-start.log). Inspect this attempt
before considering any new launch.

## Reviewed replay

All 57 commands passed. The [runtime](inspect-run.log) took 972.62
seconds with peak sampled RSS of 583,843,840 bytes. The [process
check](verify-driver.log) matched the terminal tool return and real
driver status. The saved prefix and runtime controls matched the
completed attempt. The [full archive](build.tar.gz.sha256) includes
the 505,052,039-byte raw runtime log and matched the live build.

The [reconstruction](checked-replay.json) reproduced the audit and
verified all 4,552 inputs. The [independent review](component-review.json)
accepted 69 unchanged sources, 294 closed exports and 26 basic definitions.
It checked both operation equations with their four- and three-variable
maps, the renamed type in the recurrence laws and 72 abbreviation
snapshots. The three axioms and 34 rewrites were preserved. Registered
units increased from 734 to 805. Mathematical sources increased from
627 to 696 of 1,758. There are 1,062 sources remaining in this sequence.

The result SHA-256 is `6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366`.
The review SHA-256 is `cb973a0d3f3cb663b1ddf4fcdffdea0becb2f824d494bb7f67846762b0633bba`.
This is a component review. The next row is 356.
`proof_acceptance=false` and `full_port_complete=false` remain in force.
