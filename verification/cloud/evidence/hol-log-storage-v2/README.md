# Row 145 failure log recovery

The [failure archive](../hol-rows-111-166-v4/README.md) preserves
the original log. The [utility](../../hol_log_cold.py) checked its
committed Git blob and compared the unpacked working copy, failed
receipt, result and diagnosis. See the [dry run](dry.json) and
[nine fixture tests](tests.log). Restore the optional working
copy before repeating the original failure review.

```sh
python3 -B verification/cloud/hol_log_cold.py restore verification/cloud/evidence/hol-log-storage-v2/manifest.json --sha256 c0290c12e70b732419d3ed223cdd924cd7005329316d72a64544caca0c6e9974 --apply
```

The replay remains failed. `full_port_complete=false`.
