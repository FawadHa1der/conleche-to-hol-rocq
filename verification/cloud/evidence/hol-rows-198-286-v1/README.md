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
