# Timed stop in the low-byte flag proof

[The 3,200-module selection](delta.json) is unchanged from the
[queued plan](../agua-guards-and-map-v1/README.md). The three
unavailable linked modules are outside this closure.

The [review](diagnostics.json) records 458 reuses and one fresh
compile of X64MainMapDecode. X64MainMapFlags reached the 300-second
wall cap while reducing a register update in classified. The peak
was 889,102,336 bytes. The [archived inputs and logs](archive.json)
were [reconstructed and compared](restore.json) and all 459 successful
compiler results passed their [origin check](check-origins.log).
The [next attempt](../agua-guards-and-map-v3/README.md) uses explicit
register lemmas with the same limit. `full_port_complete=false`.
