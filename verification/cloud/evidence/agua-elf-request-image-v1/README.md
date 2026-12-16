# Constructing the ELF image for both job-count branches

[The new selection](delta.json) extends the [return-slot proof](../agua-elf-return-slot-v1/README.md).
Seven targets select 2,054 modules and 24,943 direct imports. There
are 41 additional modules beyond the active verdict audit. Test this
selection in place of separate builds for the caller, output, PLT
and return slot.

[The construction](../../../../rocq/AguaLELFRequestImage.v) takes a
background byte function. It overlays 345 pieces and the four original
checker slices, including 1,132,694 bytes of text. The finite
[placement check](../../../../rocq/X64ELFRequestPieces.v) sorts and
checks the short pieces alone. The [preservation lemmas](../../../../rocq/X64ELFSparse.v)
keep all 1,441,908 pin bytes equal to the original background. On a file
that satisfies the old image and phase-A slice hypotheses, the proposed
equality is pointwise.

The [static reconstruction](image.json) matched the 2,711,704-byte
archive. The short pieces cover 10,506 bytes, the original checker
slices cover 1,134,630 and the remaining 1,566,568 are copied from
the background. [29 checks](static-tests.log) passed, including
changes to each short piece, layout, row order, pin data and code.

From the repository root, reconstruct the provisional inputs in a fresh directory.

```sh
cd verification/cloud
python3 -B rocq_plan_delta.py unpack evidence/agua-elf-print-request-v1/plan.json evidence/agua-elf-request-image-v1/inputs evidence/agua-elf-request-image-v1/delta.json
```

To repeat the byte and mutation checks from `verification/cloud` with
the pinned inputs available, run

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
export X64_CHECKER_GROUPS=/workspace/.proof-native/agua-pending-verdict-v9
python3 -B inspect_x64_request_image.py --elf "$X64_CHECKER_ELF" --groups "$X64_CHECKER_GROUPS"
python3 -B -m unittest -v test_inspect_x64_request_image test_inspect_x64_whole_guard test_inspect_x64_output test_inspect_x64_caller test_inspect_x64_plt test_x64_output_literals
```

The Rocq files remain uncompiled and unaudited. The sequential draft
starts with a prepared input, allocation and stack. The other job-count
branch stops at phase A entry. The loader, actual library effects,
worker execution and final exit remain open. `full_port_complete=false`.
