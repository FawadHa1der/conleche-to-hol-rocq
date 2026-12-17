# Preserve the row 115 observer failure

The [failed v6 replay](../hol-rows-111-166-v6/README.md) retains
its complete 350,656,377-byte log in the committed archive. The
[plan](manifest.json) and [dry run](dry.json) cover only the optional
unpacked copy. Restore that copy before the original live review.

```sh
python3 -B verification/cloud/hol_log_cold.py restore verification/cloud/evidence/hol-log-storage-v4/manifest.json --sha256 adc1dc54d10873cecff6c186509832e3b4b98fe4f39d25ec4e9c36bcbb49b6a5 --apply
```

`full_port_complete=false`.

The [applied operation](apply-tool.json) matched the pinned manifest
and retired the optional log copy. The compressed archive remains in Git.
