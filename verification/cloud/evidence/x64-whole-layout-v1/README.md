# Layout of the pinned checker image

[The complete comparison](layout.json) aligns the pinned checker.s
with the Linux PIE at virtual addresses 0x16e53c through 0x282dd1.
It checks all 1,132,694 bytes in the text range, all 38,562 bytes in
the twelve read-only declarations, the 1,835 text symbols and the data
symbols. None of the 35 inspected dynamic relocations overlaps those
ranges. The [eight tests](tests.log) include rejecting changed operands,
targets, read-only values and illegal encodings of addresses.

The [tables](tables.tar.gz) are indexed by the 226,191 parsed directives.
Labels take zero bytes. The offsets include a final sentinel. The layout
has 206,894 instructions, 19,297 labels and 14,263 distinct label addresses.
The target of each of the 39,698 direct transfers is checked by reading
its signed displacement from the executable and adding it to the next PC.
This allows several names to denote the same destination. A total of
206 instructions occupy eleven bytes and 136 occupy twelve. The general
fetch proof must therefore handle more than ten bytes.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker
python3 -B verification/cloud/inspect_x64_checker_layout.py --elf "$X64_CHECKER_ELF" --output /workspace/.proof-native/x64-whole-layout-v1
python3 -B verification/cloud/test_x64_checker_layout.py -v
```

Use a fresh output path when repeating the check. The table hashes and
the exact extractor and disassembler hashes are in the comparison.
The finite comparison relies on GNU objdump for instruction boundaries
and nontransfer operands. It gives no Rocq credit for decoding, Host
construction, the ELF loader or execution. `full_port_complete=false`.
