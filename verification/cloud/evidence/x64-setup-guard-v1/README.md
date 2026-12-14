# Seven scalar instructions at ca_setup

The recursive kernel check covered [X64SetupGuardBytes](../../../../rocq/X64SetupGuardBytes.v)
and [X64DriverModeAbi](../../../../rocq/X64DriverModeAbi.v). The closure has
196 modules, 2,225 import edges, one new compile and 195 verified reuses.
All four assumption categories were empty. The kernel receipt SHA-256 is
`7de625ee67a26c79bc3d93a2f0ce2ded510bd94a62f89e60e03fb719913f5475`.

On entry at ca_setup, the size failure, negative input length and negative
pin length reach ca_abi_decline in three, five and seven steps respectively.
With the image, separation, readable stack and size/sign conditions of
actual_driver_to_stores, the composed 24 steps from ca_start reach the first
descriptor store at 0x199111. The earlier writes preserve the seven fetched
instructions. This prefix needs no Host premise. The additional continuation
to ca_enter assumes setup ownership, the allocation equality and a linked
Host for the descriptor stores and tail. The decline return, loader and
whole-machine correspondence remain open.

[The image report](image.json) records 39 bytes at 0x1990ea, all three
signed branch displacements to 0x1ae883, and no overlapping relocation among
35 inspected. The inspection is separate from the kernel check. Reproduce
from the repository root with

```
python3 -B verification/cloud/inspect_x64_setup_guard.py --elf /workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker --assembly con-agua-hol-light/artifact/checker.s
```
