# Transport the decoder result along relative_address

Use equality elimination with the exact predicate that checks the
decoded target. This [edit](X64PinNumericBytes.v) changes only the
proof of transferred. Its premise is still the generated pinTransfer
equality. The same 11 signed transfers apply it to specific instructions.

The [diagnostic](verified.log) checked 6,683 objects and 86,977 origin
files. The compiler command completed in 1.909 seconds after the
[previous diagnostic](../x64-pin-transfer-focus-v1/README.md)
timed out before Qed. Keep the original [failed full build](../agua-worker-pins-build-v2/README.md)
and the [diagnostic archive](build.tar.zst.sha256). The successful
source needs a full incremental compilation and recursive checking.
No diagnostic object is reused.

`proof_acceptance=false`, `full_port_complete=false`.
