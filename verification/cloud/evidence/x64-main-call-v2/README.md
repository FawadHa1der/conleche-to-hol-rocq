# Main CALL and embedded pin layout compile

The [call comparison](../x64-main-call-v1/README.md) still applies.
The only changed source is AguaLELFMainCall. It passes the explicit
return slot, address, memory, bias and text to frame_text before
proving separation. The new proofs compile in 2.15 seconds for the
entry state and 0.83 seconds for the file model. The three new
assumption queries were closed.

The [diagnostic](diagnostics.json) and [origin inspection](check-origins.log)
cover all 423 modules, including 421 copies. [Build evidence](build.tar.gz)
and [new compiler outputs](new-compiler-outputs.tar.gz) are separate.
Check both SHA-256 sidecars from the repository root. A recursive kernel
audit, composition with the loaded driver and verification of the caller
instructions after return remain open. `full_port_complete=false`.
