# Pin comparison in the loaded checker

The [artifact check](pin-loop.json) starts at the [cap_check return](../x64-cap-body-v1/README.md).
It reads the executable PT_LOAD slice at virtual addresses 1,844,449 through
1,844,625 inclusive. The 177 bytes encode 30 instructions, including eleven
relative transfers. The source and inlined staged programs share a 21,375-byte
literal, starting at byte 17,099 of the checker ROM. The checker uses byte
array 244. The inspection checks both descriptor offsets, the unaligned
constant load, all corresponding setup stores and the staged function order.

[All 39 x64 tests](artifact-tests.log) passed with the pinned ELF, including
seven pin-loop tests. They compare the Rocq literal and instruction boundaries
to the loaded image and reject changes to bytes, branch targets, source
operands, ROM initialization and relocation ranges. The decoder in
`rocq/X64CheckAPinBytes.v` also compiled separately. The finite calculation
for a prefix match gives 7 + 21,375 × 17 + 6 = 363,388 instructions from the
return through the CALL. This calculation requires the memory, prefix and
fuel conditions in the report. It stops before the first instruction of
`presize_tables`. Recursive kernel checking and correspondence remain open.
`full_port_complete=false`.

Run from the repository root with the verified Linux binary.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker
python3 -B verification/cloud/inspect_x64_pin_loop.py --elf "$X64_CHECKER_ELF" --assembly con-agua-hol-light/artifact/checker.s
python3 -B -m unittest discover -s verification/cloud -p 'test_x64_*.py' -v
sha256sum -c verification/cloud/evidence/x64-pin-artifact-v1/files.sha256
```
