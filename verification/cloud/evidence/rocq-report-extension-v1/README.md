# Recheck a growing Rocq assumption report

The [verifier](../../rocq_report_extension.py) reads the last pinned
coverage file and reconstructs the ordered queries from the original
sources. Each new selection supplies its own comparison, query manifest
and expected counts and digest. A successful retry also supplies its
own comparison. A preview checks the sources only.

The result check binds the requested build to its source graph,
pins and monitored compiler history. It validates every original
and new query, log, receipt and timing. It checks grouped commands
independently and requires each inherited result to match the prior
coverage. An incomplete compiler run cannot produce final coverage.
Keep the original proofs, command outputs and compiler origins available.

[Thirteen tests](tests.log) passed, including changed hashes, omitted
or reordered names, wrong graphs, conflicting records and overlapping
commands. The [recheck](check.log) reproduced the exact preview and
coverage bytes for all 20 closed reports in the presize retry, covering
1,715 names across 338 sources. The measured result check took 0.724
seconds on this host. The timing excludes compilation and kernel checking.

Run from the repository root with the pinned Python and the original
Linux builds available.

```bash
export PYTHONPATH=verification/cloud
py=/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12
"$py" -B -m unittest -v test_rocq_report_extension
"$py" -B verification/cloud/evidence/rocq-report-extension-v1/check.py
```

No additional proof credit. `proof_acceptance=false`, `full_port_complete=false`.
