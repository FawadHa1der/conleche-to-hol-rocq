# Linux checker ELF metadata

The [inspection](metadata.json) checked the complete 2,711,704-byte ELF
and the text and read-only data hashes from the [image comparison](../x64-whole-layout-v1/README.md).
The exact [Rocq literals](../../../../rocq/X64CheckerELFBytes.v) reproduce
three slices from this file.

| File offset | Bytes | Contents |
| ---: | ---: | --- |
| 0 | 680 | ELF64 header and 11 program headers |
| 2,629,568 | 416 | 26 dynamic table entries |
| 1,984 | 840 | 9 regular and 26 PLT RELA records |

The four loadable ranges include a read-only executable range mapping
file offset 1,493,968 to virtual address 1,498,064. The checker text
starts 2,412 bytes later. The ELF entry is distinct from the exported
ca_start at virtual address 1,675,062. The three relative, six global
and 26 jump-slot relocations write eight bytes each to separate
writable slots beyond the checker text. All [seven finite tests](tests.log)
passed, including changes to sizes, permissions, destinations and hashes.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker
python3 -B verification/cloud/test_checker_elf_metadata.py -v
python3 -B verification/cloud/checker_elf_metadata.py --elf "$X64_CHECKER_ELF"
```

The extractor compares the checked-in literals by default. Use
`--output` with a new filename for a separate copy. These checks do
not run the binary or prove loader behavior. `full_port_complete=false`.

## Independent literal comparison

The [readback](literal-comparison.json) parsed all 226,191 literal rows
in the 46 grouped sources and compared the bytes and directive widths.
It also read the three metadata lists directly from the Rocq file.
It used neither the disassembler nor the generator. All 1,134,630
bytes matched at the four file offsets used by the mapping proof.
The other 1,577,074 file bytes are outside those four slices.

The first development comparison rejected a wrapped metadata row
because it split the list at an indented continuation. The parser now
requires the start of another map expression. The [four tests](content-tests.log)
include wrapped literals, noncanonical bytes, incorrect grouping,
overlong instructions and mutations at both ends of every slice.

```sh
export X64_CHECKER_GROUPS=/workspace/.proof-native/checker-byte-groups-v1
python3 -B verification/cloud/check_checker_elf_content.py --elf "$X64_CHECKER_ELF" --groups "$X64_CHECKER_GROUPS"
python3 -B verification/cloud/test_checker_elf_content.py -v
```
