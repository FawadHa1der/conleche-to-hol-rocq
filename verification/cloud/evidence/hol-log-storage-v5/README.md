# Reclaim a duplicate log after reviewing declaration 43

The [failed v7 run](../hol-rows-111-166-v7/README.md) preserves the
351,268,324-byte command log in its committed archive. The [plan](manifest.json)
and [dry run](dry.json) cover only its optional unpacked copy. To
restore before rerunning the live review, use this command.

```sh
python3 -B verification/cloud/hol_log_cold.py restore verification/cloud/evidence/hol-log-storage-v5/manifest.json --sha256 ee870c98d189c19d74be09258269aa52a1afb26353b29626477f7de9d51b0adc --apply
```

`full_port_complete=false`.

The [tool return](apply-tool.json) confirms retirement of this one
unpacked file. The next reviewer reads the committed archive directly.
