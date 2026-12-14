# From reserved pins into the first anonymous name call

These three finite inspections compare the pinned assembly, executable
load segment, two staged programs and Rocq byte literals. The relative
targets include both calls and the failure branches.

| Slice | Checked bytes | Matching path |
| --- | ---: | --- |
| [intern_reserved_pins](intern_entry.json) | 71 | 13 instructions to rom_names_to(0, 51, 1) |
| [rom_names_to](rom_names.json) | 166 | 14 instructions to rom_name(0) |
| [rom_name](rom_name.json) | 148 | 19 instructions to rom_name(1), then 17 to intern_nanon |

Both pin literals start with bytes 01 00. The first tag selects the
recursive reader and the second selects the anonymous interner.
The wrapper has an empty return, a zero-counter branch and a reader
call path. The first reader checks the physical byte array bounds.
The full original and inlined reader bodies differ. The source proof
uses inlined function 1456 with thirteen locals, retaining its exact
continuation after the parent call.

The [initial suite](artifact-tests.log) passed 65 tests. The [expanded
suite](reader-tests.log) passed 71 with the pinned ELF enabled. Two
initial source files were subsequently strengthened with the older
caller's stack frame and the next CALL. Their exact trial copies are in
[initial](initial) with the original path list. The [initial check
list](files.sha256) points to those copies. The [reader list](reader.sha256)
records the extension.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker
for piece in intern_entry rom_names rom_name
do
  python3 -B verification/cloud/inspect_x64_$piece.py --elf "$X64_CHECKER_ELF" --assembly con-agua-hol-light/artifact/checker.s
done
python3 -B -m unittest discover -s verification/cloud -p 'test_x64_*.py' -v
sha256sum -c verification/cloud/evidence/x64-rom-names-artifact-v1/files.sha256
sha256sum -c verification/cloud/evidence/x64-rom-names-artifact-v1/reader.sha256
```

The [diagnostic archive](diagnostics.tar.gz) retains 19 compiler
successes, eight failed attempts and five resource stops. One attempt
used the wrong dependency order and another selected a stale object.
The revised trial helper checks direct dependency hashes before reuse.
All fourteen new Rocq files match successful trial compiles. Copied
objects and symbol indices are excluded. These are development trials.
A separate complete recursive check is needed for kernel credit.
Neither the interner body nor the full checker is proved here.
`full_port_complete=false`.
