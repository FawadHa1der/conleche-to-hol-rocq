# Generated checker table and all descriptor writes

The full Rocq kernel check of **239 modules** and 2,792 import edges passed
after 11 fresh compiles and 228 authenticated Linux reuses. All four
assumption categories were empty. The command took 145.53 seconds with a
reported peak of 3,474,936 KiB. Receipt SHA-256
`1c609e770fc6a715c317382c043c5874f56714cb21c887635d74472cddc3f31c`.

[X64CheckerSetup](../../../../rocq/X64CheckerSetup.v) derives the region
requirement and MODE displacement from the actual generated table. The
declaration of MODE as global 8 is at ConAgua/Arena/Globals.lean line 27.
The first 24 instructions reach the descriptor stores. This theorem still
uses a matching Host to continue past that point.

[X64CheckerStores](../../../../rocq/X64CheckerStores.v) independently
proves the extracted 5,361 groups implement the exact generated ABI values
and offsets. The sequence executes 10,901 scalar instructions over 87,904
bytes. Each fetch uses current memory. Loaded bytes, separation of the stores
from the instruction image, and ownership of the destination words are
premises. The proof gives the memory and register contract and preserves an
arbitrary loaded suffix at the next PC.

The [finite artifact comparison](../x64-setup-stores.json) independently
reconstructs the checker table's 183 positions, ROM and sizes, verifies the
generated setup chunk, and compares all emitted stores with the pinned
assembly and file-backed ELF. The [extractor](../../emit_x64_setup_stores.py)
reads the payload and displacement bytes from the ELF. The kernel checks
their semantics. Reading ELF files and loading them remain external.

Reproduce with the pinned Linux files from the repository root.

```sh
python3 -B verification/cloud/test_x64_setup_stores.py
python3 -B verification/cloud/inspect_x64_setup_stores.py --elf /workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker --assembly con-agua-hol-light/artifact/checker.s --generated /workspace/.proof-native/linux-generated
python3 -B verification/cloud/emit_x64_setup_stores.py --elf /workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker --assembly con-agua-hol-light/artifact/checker.s --generated /workspace/.proof-native/linux-generated
```

The last command verifies the generated Rocq file. Pass `--write NEW_PATH`
to create a fresh copy. No execution occurred in the superseded v1 plan.
