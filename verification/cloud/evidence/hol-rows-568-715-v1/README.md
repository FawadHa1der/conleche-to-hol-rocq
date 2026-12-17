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
