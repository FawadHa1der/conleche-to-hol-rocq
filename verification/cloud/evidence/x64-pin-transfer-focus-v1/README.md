# Introduce the signed branch hypothesis explicitly

The [first edit](X64PinNumericBytes.v) unfolds pinTransfer in the premise
and supplies the position and width to relative_address. The compiler
finished the last tactic but hit the 45-second limit before reporting
Qed. The [verified diagnostic](verified.log) and [archive](build.tar.zst.sha256)
preserve the outcome. No object can be reused from this run.

`proof_acceptance=false`, `full_port_complete=false`.
