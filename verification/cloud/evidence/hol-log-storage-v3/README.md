# Row 153 failure log recovery

The failed [integrated trial](../hol-rows-111-166-v5/README.md) remains
failed. Its committed archive contains the entire 345,866,711-byte
log. After the [dry run](dry.json) and verification of its committed
archive, receipt, result, diagnosis and live bytes, only the optional
unpacked log was retired. Restore it to repeat the original review.

```sh
python3 -B verification/cloud/hol_log_cold.py restore verification/cloud/evidence/hol-log-storage-v3/manifest.json --sha256 81bb3c642c1d328df69bd140e0b4484493f2fe75d97f6184e13445c9f3d05ecf --apply
```

`full_port_complete=false`.
