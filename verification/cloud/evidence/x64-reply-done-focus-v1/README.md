# Isolate the external PUSH and RET

The [candidate](X64ReplyDone.v) proves both steps from an arbitrary
machine with RSI holding the target, the current stack word mapped
and the loaded code available before and after the write. The RET
uses the word loaded back from that store.

The [diagnostic review](verified.log) verified 1,866 objects and
26,504 origin files from the [second trace selection](../x64-reply-trace-v2/README.md).
The timed compiler completed in 11.695 seconds. The [archive](build.tar.zst.sha256)
matched the full attempt. The object is diagnostic only and has
no reusable marker.

`proof_acceptance=false`, `full_port_complete=false`.
