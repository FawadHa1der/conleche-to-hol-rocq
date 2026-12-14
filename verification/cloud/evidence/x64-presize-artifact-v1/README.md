# Staged and encoded presize_tables

The [finite inspection](presize.json) reconstructs the function beginning
at the final CALL target from the [pin loop](../x64-pin-artifact-v1/README.md).
All 804 bytes and 186 instructions through RET match the pinned ELF and
assembly. The check resolves 22 branches, including three transfers to
ca_error, and verifies the return site in the caller. The three rounds
derive their shifts and table indices from the staged programs and the
descriptor layout. They use the input length at R15 + 1,480.

The first arithmetic block ends after 23 instructions (83 bytes). The
following instruction copies the proposed size from RBX to R12. The
[46 tests](artifact-tests.log) include a comparison of the initial Rocq
opcodes and literal with that block, one-bit changes in all 804 positions
and independent checks of instruction operands and branch displacements.

This evidence establishes a finite comparison. It gives no execution or
kernel credit. The caller still needs the actual loaded memory, and the
conditional writes and return need machine proofs.
`full_port_complete=false`.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker
python3 -B verification/cloud/inspect_x64_presize.py --elf "$X64_CHECKER_ELF" --assembly con-agua-hol-light/artifact/checker.s
python3 -B -m unittest discover -s verification/cloud -p 'test_x64_*.py' -v
sha256sum -c verification/cloud/evidence/x64-presize-artifact-v1/files.sha256
```

## Compiler trials

All six changed Rocq modules compiled in the [serial trials](diagnostics.tar.gz).
Each trial retains the input hashes, proof source, receipt and command log.
The archive excludes copied objects. The first failed trials exposed
expensive conversion of the nested pin stores, the six shift groups,
the conditional write and the continuation locals. Explicit memory
projection lemmas and induction on the shift list avoid these reductions.
The final trials also corrected a sequence match and driver composition.

`X64DriverPresize.checker_first_amount` composes the previous matching path
with the 23 prefix instructions. It identifies RBX with the staged amount
for input array 243 and shift 6. The source interpreter runs the whole
inlined presize function and exposes all three header updates and its
continuation at intern_reserved_pins. The first native block stops before
the guard on the first update. The proposed total of 375,345 instructions
is compiler-only pending a complete recursive check. The latest checked
boundary is the [CALL after the matching pin loop](../x64-pin-loop-v1/README.md).
