# Isolated reply status diagnosis

The [source](X64ReplyStatus.v) separates the outcome and result proofs.
It passed the earlier conjunction but timed out during the final loaded
image proof. The [receipt review](verified.log) covers both commands and
the [archive](build.tar.zst.sha256) matches the complete failed attempt.

See the [next trial](../x64-reply-status-focus-v2/README.md) for the
successful diagnostic and the common input checks. Neither trial confers
proof credit. `proof_acceptance=false`, `full_port_complete=false`.
