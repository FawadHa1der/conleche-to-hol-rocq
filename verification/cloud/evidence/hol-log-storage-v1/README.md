# Storage for superseded HOL replay logs

The [utility](../../hol_log_cold.py) covers seven failed replays only.
It compares each unpacked command log byte for byte with its existing
Git archive, verifies the receipt, result and failure review, and pins
the file metadata for restoration. It rejects linked or altered files.
It never writes to a repository archive or a successful build.
It must operate outside active jobs on a quiescent workspace.

The [nine tests](tests.log) exercise temporary repositories, including
round trips, simulated interrupted operations, altered bytes, changed
receipts, absent Git blobs and links. The missing path diagnostic in
the Git test is intentional. No workspace logs were changed by these tests.
`full_port_complete=false`.
