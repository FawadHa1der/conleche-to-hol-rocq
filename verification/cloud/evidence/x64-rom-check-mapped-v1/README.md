# Derive the reserved reader outcome on the mapped path

The [draft](../../../../rocq/X64DriverCheckAMapped.v) starts with
ReaderInputs, a bound on the load bias, the checker text in memory and
separation. It derives Setup, follows the existing decoded path to the
first anonymous miss, then classifies the numeric check_a suffix on
every stream. The branch proofs cover guarded calls, unsuccessful
traversals, source errors and exhaustion. They use the earlier
[reader_return](../x64-rom-check-return-v6/README.md) for a successful
reserved return. The statement does not assume that success.

[Both source planners](compare.py) produced the same plan and pins for
1,792 sources, 27,130 imports and 20 targets. The query inventory has
17 names in four files. The full selection still needs compilation,
assumption reports and recursive kernel checking. The decoded prefix
and numeric suffix need further integration with the complete driver.

`proof_acceptance=false` and `full_port_complete=false`.
