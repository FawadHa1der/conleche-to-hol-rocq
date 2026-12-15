# Worker shutdown audit attempt 3

After the two dependency checks and all 1,743 compiler receipt checks,
the runner refused the recursive command before launch. Measured headroom
was 24,074,649,600 bytes against the 16 GiB cap plus 7 GiB reserve
(24,696,061,952 bytes). No kernel result was obtained.

See the [driver log](driver.log) and [build archive](build.tar.gz).
This archive omits only the unchanged objects from the [first
attempt](../main-stop-acquired-v1/README.md). All failures remain recorded.
The resource limits are unchanged. `full_port_complete=false`.
