# Use the record span directly in prepare

The [original build](../agua-worker-capacity-build-v1/README.md)
failed in the proof of prepare. Rewriting by the existing equality
EndRecord exposes the lower bound already proved by reserve.
The [focused run](verified.log) verified 6,680 objects, passed the
dependency command and reached the end of both proof namespaces.
The 45-second diagnostic limit stopped the compiler before the
terminal assumption command completed. The [archive](build.tar.zst.sha256)
contains the source, both receipts and logs. This attempt supplies
no reusable object, assumption result or kernel credit. Retry the
same bytes with the full incremental driver.

`proof_acceptance=false`, `full_port_complete=false`.
