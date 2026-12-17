# Independent HOL review for rows 568–715

The [offline review](offline.json) covered 148 original sources,
453 exports, 44 direct definitions, three recursive definitions and
one inductive relation. Its plan, observer and continuation [match
the runner](compare.log). All [ten tests](tests.log) passed. The
[reviewer](review.py) checks the pinned driver, previous results,
exit status, inventory and requests. The [relation review](irun_review.py)
independently reconstructs the rules, induction, cases and primitive
least relation. It compares the event at registration with all three
witnesses, checks the hidden head and reconciles the final state.

From this directory reproduce the source checks with

```sh
python3 -B review.py --offline
python3 -B -m unittest -v test_review
```

For live review, first authenticate the completed row 567 result
and independent component review. Pin their SHA-256 digests in the
[driver](../../hol_knot_irun.py) and review.py. Reproduce the
source previews and tests. Keep the serial command policy and the
entire previous chain. Save the monitored launch and real status,
reconstruct the replay with the driver and save checked-replay.json.
Then run the independent review from the checkout root.

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/evidence/hol-rows-568-715-v1/review.py --last 715 --version 1
```

No new replay credit. `proof_acceptance=false`, `full_port_complete=false`.

## Pinned predecessor

The [reviewed row 567 result](../hol-rows-356-567-v2/README.md) now
supplies both digests. All [41 runner tests](runner-pinned-tests.log)
and [10 reviewer tests](pinned-tests.log) passed after pinning. Both
offline previews were byte-identical to their unpinned versions.
From the checkout root, preview the complete live predecessor chain
with an unused build directory.

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_knot_irun.py --build /workspace/.proof-native/hol-rows-568-715-v1 \
  --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 \
  --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d \
  --through197 /workspace/.proof-native/hol-rows-167-197-v1 cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42 \
  --through286 /workspace/.proof-native/hol-rows-198-286-v1 393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997 \
  --through355 /workspace/.proof-native/hol-rows-287-355-v1 6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366 \
  --through567 /workspace/.proof-native/hol-rows-356-567-v2 2b313825a8239a44d9a581de83a55e59905d23f9dd123d8629761f973fc0ea24 \
  --review-sha256 bd9530609e64ee04ceaa4f9867f06b79540296a1c689f21430f56ded7c591d7f --last 715
```

Execution requires the monitored driver and normal resource checks.
Preserve any failed attempts. No new replay credit.

The [full preview](preview.json) verified all six predecessor builds
and the pinned review. It selected 139 commands for the 148 sources
and the same relation and witnesses as the offline comparison.
The preview executes no proof commands.

## Live replay

The [prefix check](inspect-start.log) compared the launch preview
with the actual driver output and checked all 138 completed command
receipts in sequence. The 136 compilation commands, link and object
inventory passed. The [runtime request](request.gz) binds all
6,650 inputs. The [admission](admission.gz) and [driver prefix](driver-prefix.gz)
are saved before the runtime exits. Replay and independent review
are pending.

The monitored driver exited 1 with raw wait status 256. The
[terminal receipt inspection](inspect-failure.log) found a stack
overflow while loading Source_fueled_run in command 139. HOL exited
2 after 1,524.154 seconds, with a sampled peak of 909,905,920 bytes
and minimum headroom of 17,732,780,032 bytes. The first post-run
inspector expected an outputs field on a failed command and stopped
with a KeyError. Its empty inspect-run.log is retained. The corrected
inspection checked the failure receipt, complete log, driver prefix,
request and admission. [Archive verification](verify-archive.log)
matched all 3,134 live entries including the 558,177,934-byte log.

No successor may use this result as proof evidence. Credit remains
at 908 of 1,758 catalogue sources. Test bounded use of the cases
theorem on row 568 before repeating the full replay.
