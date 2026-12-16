# Buffered x64 fallback through checker entry

The [selection](delta.json) against the [request base](../agua-elf-request-rows-v1/plan.json)
has 514 modules and 6,953 imports. Its 506 dependencies match
the [read audit](../x64-main-read-local-v4/README.md). Eight new
drafts compose the separate machine traces and supply joint witnesses
for their service premises.

* `X64MainReadComplete.fallback_to_close` follows the fallback at RVA
  1498498 to the return frame of the close service.
* `X64MainRegionInput.from_buffer` follows that same return through
  region allocation. `X64MainBufferedCall.fallback_to_checker` gives
  the original bytes at RDI and their length in RSI, for either
  checker call site.
* `X64MainJointWitness.demo` supplies the fallback memory, jobs word,
  descriptor, stack and seven service models. With a one-byte size hint
  and two input bytes `00 ff`, the first two-byte buffer must grow
  before the next read. The only remaining premise of this example
  is `FileRanges f`.

These are existential paths from a synthetic initial state. They do
not yet cover the loader, the earlier startup path, Linux or libc
behavior, failed services, checker execution or final process result.

The [fallback](read_fallback.json), [loop](read_loop.json),
[growth](grow.json) and [region](region.json) reports use the archived
executable with SHA256
`1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6`.
Run the four `inspect_x64_main_*.py` scripts in `verification/cloud`
with `--elf` pointing at that image. The [75 tests](x64-tests.log)
passed with the same path in `X64_CHECKER_ELF`. These are static
checks. All eight drafts still need compilation and a recursive audit.
`full_port_complete=false`.
