# Recursive audit of the pending verdict and x64 guard

The [kernel receipt](kernel-receipt.json) records exit zero after
6,245.01 seconds. All four categories in the [context summary](kernel-summary.txt)
are empty. The seven roots reached all 2,013 project libraries once.
The [driver log](driver.log) records 2,013 reuses and no new compiles.
The [origin check](check-origins.log) revalidated 24,155 files.

The [launch](launch-tool-return.json) uses the [v9 compilation](../agua-pending-verdict-v9/README.md)
with the same [plan](plan.json) and [source pins](pins.json). The
24,187 direct imports include the whole 1,333-module selection of the
[interrupted audit](../agua-loaded-elf-driver-v7/README.md). That
attempt has no kernel result. This independent run also includes the
569 linked checker, 423 main CALL and 1,040 pending source modules
with unchanged source hashes and direct imports. These sets overlap.

## Scope

[main_guard_status](../../../../rocq/AguaLELFVerdict.v) starts from a
prepared caller, with a 48-byte saved frame, 1,441,908 pin bytes, a
731-byte gap, a length bound on the input and the stated image and
memory construction. The numeric execution runs through the checker
CALL, the return, ten caller instructions and the five-instruction
print guard. The acceptance PC is reached exactly when the returned
RDX differs from W 1 and CompletedPending holds on the input and
pins. This leaves the meaning of the checks, resource sufficiency,
startup, output and exit open. `full_port_complete=false`.

## Evidence

The [input inspection](inspect-start.log) bound 4,033 inputs, the
kernel executable, command and limits. The [resource record](inspect-kernel.log)
reports peak group RSS of 7,828,258,816 bytes and minimum headroom of
13,329,301,504 bytes. The limits were 14,400 seconds, 10 GiB RSS
and 7 GiB required headroom.

The [reconnection record](reconnect.log) was collected after the Cloud
terminal lost session 42656. The session lookup reported
`write_stdin failed: Unknown process id 42656`. No original terminal
return was available. The Linux driver and its child continued running.
The [final inspection](inspect-finish.log) matched the kernel process,
its request, the saved log prefix at 1,485 library starts and the exact
sample line within 61,014 samples. It then checked the hashed receipt,
log, driver result, library set and context summary.

The [build](build.tar.gz) includes the original command log, samples,
receipts, controls and driver result. Reused objects are in the v9
compiler lineage. Check the [archive digest](build.tar.gz.sha256)
with `sha256sum -c` from the repository root. With the original
Linux builds and the selected sources available, run from here

```sh
python3 -B inspect-finish.py | cmp - inspect-finish.log
```
