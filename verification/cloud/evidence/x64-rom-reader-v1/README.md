# Focused x64 ROM reader

Use the complete dependency closure of X64DriverRomScan for reader
diagnostics. All 765 modules belong to the previous
[4,012-module plan](../agua-worker-joint-params-v12/README.md).
Only X64RomWordSteps changed, with identical imports. Preserve the word
image and slots through register and flag transport on abstract states.
The driver still checks both coqdep passes, source and object pins and
every reused compile. Expand [delta.json](delta.json) as for
[the first diagnostic](../agua-ordered-effects-v1/README.md).

This selection does not replace the integrated audit.

## Compiler diagnostic

The driver exited 1 with 758 verified reuses, 0 new successes,
1 direct failures and 6 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 1,572 files and the [origin check](check-origins.log) verified
758 successful compiles across 10,411 files.

The focused driver took about 48 seconds after the first launch poll,
including a 45-second compiler timeout. reloaded_image and the
continuation passed. The timeout occurred on the word-image projection
immediately after the parent frame construction.
No new kernel credit is claimed. `full_port_complete=false`.
