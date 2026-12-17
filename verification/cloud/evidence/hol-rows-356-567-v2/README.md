# Reviewed replay request for HOL rows 356 through 567

The [source review](offline.json) is byte-identical to [the earlier
preview](../hol-rows-356-567-v1/offline.json). It covers 212 unchanged
sources, 810 named exports, 78 direct and 29 recursive definitions,
one datatype and two type witnesses. The [194-command schedule](preview.json)
retains the observers, OCaml options, runtime, complete command inputs
and outputs, and admission checks. All five earlier results must be
verified. The two additional controls are [the supervisor and review
module](../hol-sha256-v1/README.md).

The [independent reviewer](review.py) binds the original runner only
to the predecessor, and the new runner to every new command. Both
[original tests](tests.log) and [extended tests](runner-retest.log)
passed. Reproduce the live predecessor preview from the repository
root before launch with

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_knot_lfp.py --build /workspace/.proof-native/hol-rows-356-567-v2 \
  --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 \
  --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d \
  --through197 /workspace/.proof-native/hol-rows-167-197-v1 cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42 \
  --through286 /workspace/.proof-native/hol-rows-198-286-v1 393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997 \
  --through355 /workspace/.proof-native/hol-rows-287-355-v1 6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366 \
  --review-sha256 cb973a0d3f3cb663b1ddf4fcdffdea0becb2f824d494bb7f67846762b0633bba --last 567
```

For execution use the monitor in the recorded launch. After a
disconnect, inspect the driver exit, process and result files before
considering any retry. For a completed run append `--check` to the
preview command and save its complete output in checked-replay.json.
Run the following from the same checkout with the same interpreter.

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/evidence/hol-rows-356-567-v2/review.py --last 567 --version 2
```

Live replay and independent acceptance are pending.
`proof_acceptance=false`, `full_port_complete=false`.

## Live execution

The [monitored launch](launch-tool-return.json) began at
2026-12-17 08:38:20 UTC. The [initial check](inspect-launch.log)
matched the recorded argv, interpreter, monitor, driver and helper
pins. The [start record](driver-start.json) identifies the exact
processes. Check driver.log, driver-exit.json and the original
attempt directory before considering another launch. Startup
includes reconstruction of the five earlier builds. No acceptance
is inferred from an empty log or any individual successful command.

## Runtime admission

All 191 compilation commands, the link and the linked unit inventory
reported success. The [inspection](inspect-start.log) matched the
[driver prefix](driver-prefix.gz) to the preview and each attempt,
checked the evidence digests of the 193 receipts and followed their
cumulative input and output maps up to the [runtime request](request.gz).
Its 5,602 input files include the generated objects. The [admission
record](admission.gz) belongs to that same attempt. The mathematical
replay and both reviews are still pending at this checkpoint.

## Completed driver and archive

All [194 commands](driver.log) passed. The [driver exit](driver-exit.json)
and [terminal return](terminal-tool-return.json) match the [Linux wait
status](verify-driver.log). The [runtime check](inspect-run.log)
compared the stored driver prefix and request to the live build.
The final command ran for 1,261.56 seconds and peaked at 660,590,592
bytes of sampled group RSS. It recorded 558,175,806 bytes of log data.

The [complete archive](build.tar.zst.sha256) was compressed with
Zstandard. The uncompressed tar stream [matched byte for byte](verify-archive.log)
with the initial gzip archive. Both were compared against the full
live build. To check the archive from the checkout root, run

```sh
d=verification/cloud/evidence/hol-rows-356-567-v2
sha256sum -c "$d/build.tar.zst.sha256"
zstd -qdc "$d/build.tar.zst" | sha256sum
zstd -qdc "$d/build.tar.zst" | tar -df - -C /workspace/.proof-native
```

This checkpoint records successful execution. Replay reconstruction
and independent review are required before crediting the segment.

## Reviewed replay

The [reconstruction](checked-replay.json) reproduced the audit,
command input maps and all five preceding results. The [independent
review](component-review.json) accepted 212 unchanged mathematical
sources and 810 closed exports. It checked 78 direct and 29 recursive
definitions, the new source_lfp_datum type, two witnesses and 15
projections. The registry gained 111 constants and 109 basic definitions.
All three axioms and 34 rewrites were preserved. The two changes of
bound names in declarations and two in exports passed typed checks.

The accepted prefix grew from 696 to **908 of 1,758** sources.
There are 1,019 registered OCaml units. The [next selection](../hol-rows-568-715-v1/README.md)
begins at row 568. The remaining 850 sources and the end-to-end
correspondences remain open. `full_port_complete=false`.
