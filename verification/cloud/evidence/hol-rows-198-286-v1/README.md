# HOL Light rows 198–286

The [two previews](../hol-post-handoff-v1/README.md) are preparation
only. Preserve this evidence directory and the three verified earlier
builds. Check the disk reserve, the shared proof lock and absence of a
previous launch before running this command from the checkout root.

```sh
exec /opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_post_exit.py verification/cloud/hol_knot_post.py --build /workspace/.proof-native/hol-rows-198-286-v1 --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d --through197 /workspace/.proof-native/hol-rows-167-197-v1 cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42 --review-sha256 7c644ac3342e18ccfbce4bb5ef418ab5fb51cedafc31dfb98e8edba5ddb67452 --last 286 --execute
```

Record the real launch and terminal returns. Verify the exact command
and process exit with hol_post_exit.verify. Preserve the full archive
and raw log. For reconstruction omit the monitor, replace `--execute`
with `--check` and retain the JSON as checked-replay.json. Independently
compare the [review](review.py) with the result before granting component
credit.

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/evidence/hol-rows-198-286-v1/review.py --last 286 --version 1
```

`proof_acceptance=false`, `full_port_complete=false`.

## Runtime admission

The [live preview](preview.json) verified the three reviewed
predecessors. After 80 compile commands, link and ocamlobjinfo, the
[driver prefix](driver-prefix.gz) reached the [runtime request](request.gz)
with 4,053 inputs and [admission](admission.gz) under the existing
limits. The [record](inspect-start.log) identifies the attempt.
The runtime command uses /usr/bin/env -i with the pinned ocamlrun.
Check this exact process and its full evidence before any new attempt.
There is no proof credit from compiler success or runtime admission.

## Reviewed replay

All 83 commands passed. The [verified process exit](verify-driver.log)
agrees with the [terminal return](terminal-tool-return.json).
The [runtime](inspect-run.log) took 827.81 seconds with peak sampled
RSS of 517,517,312 bytes. The saved request, admission and driver
prefix matched the completed run. The [full build](build.tar.gz.sha256)
includes the 465,960,650-byte runtime log. It was compared against the
original files.

The [reconstruction](checked-replay.json) matched the audit and all
4,053 inputs. The [independent review](component-review.json) accepted
89 unchanged sources, 321 closed exports and 29 basic definitions.
It checked 92 abbreviation snapshots and preserved the three axioms
and 34 rewrites. Registered units increased from 643 to 734. The
mathematical prefix increased from 538 to 627 of 1,758, leaving
1,131 sources in this sequence. The next row is 287.

The result SHA-256 is `393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997`.
The review SHA-256 is `f8637596fc496b45974422ce1f9b0b02519484aee84f5c1fd14484c96c0ee418`.
This is a component review. `proof_acceptance=false` and
`full_port_complete=false` remain in force.
