# Retire duplicate archives in the temporary Git fetch snapshot

The initial fetch has completed. The optional
`restore_rocq_origins.py --snapshot` tree used during that fetch
held second copies of 61 large files. The [inventory](index.json)
covers 1,070,392,714 bytes. Each matched both the checkout and the
Git blob at `f5a5a0aee27ec768e870dc6d6ed90b0bcd46a905`. The
[release](release.json) rechecked each file and removed only the
duplicate in the optional staging tree. The complete checkout and
all proof archives remain available at their original repository paths.
The [before](before.log) and [after](after.log) measurements include
filesystem allocation overhead.

Normal recovery uses the checkout. To repopulate only the optional
snapshot on this machine, run the following from this directory with
the original evidence files available.

```sh
python3 -B copies.py restore --index-sha256 0009cfacde5b7c6c20057bf1211bac6f80c67fcce4edd155e23a861326dcbfce
```

This recovery operation has not been exercised on the live snapshot.
No proof status changes. `full_port_complete=false`.
