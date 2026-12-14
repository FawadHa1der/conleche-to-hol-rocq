# Matching pins through both initial ROM tags

The [recursive build](build.tar.gz) checked X64DriverAnonymous with
612 modules and 8,144 project import edges. The runner authenticated
597 previous compiles and compiled 15 additional modules. The kernel
took 254.56 seconds with peak group RSS of 3,919,781,888 bytes. The four
categories of axioms, type-in-type dependencies, unsafe fixpoints and
assumed positivity were empty. The kernel receipt SHA-256 is
`4d860cbe5e53f132b80a903e6990fa9dd359476bd8887acadc1724cbfe5e2dbc`.
All 21 command receipts, their evidence hashes and the kernel inputs
for all 612 project sources and objects were checked.

## Execution scope

`X64DriverAnonymous.checker_to_anonymous` starts from the physical
mode-3 ABI call and a matching 21,375-byte prefix with any suffix.
In addition to the [earlier premises](../x64-intern-entry-v1/README.md),
the three new code regions must be loaded and separated. Load bias b
is nonnegative with b + 2,437,594 below 2^64. The [finite inspection](../x64-rom-names-artifact-v1/README.md)
covers 71, 166 and 148 bytes respectively.

| Segment | Scalar steps |
| --- | ---: |
| Entry through CALL to intern_reserved_pins | 375,415–375,511 |
| Vector length check and CALL to rom_names_to | 13 |
| Nonempty traversal and CALL to rom_name at cursor 0 | 14 |
| Tag 1 and recursive CALL at cursor 1 | 19 |
| Tag 0 and CALL to intern_nanon | 17 |
| Total bounds | 375,478–375,574 |

The bounds inherit the presize estimates. The last state has PC
b + 2,122,744, R14 equal to 4,611,686,018,427,366,518 and stack
distance 1,073,741,416 bytes. The two reader frames preserve older
return addresses. The generated source proof keeps the full continuation,
including timeout, failure and vector bounds outcomes. It reduces the
first traversal with fuel k + 3 to the initial interner with fuel k and
a continuation for 50 remaining names. A successful traversal needs
more than 51 units of depth.

This endpoint leaves the body of intern_nanon and the continuation
open. The error paths to ca_error, complete checker, loader, ISA and
final cross-system audits are separate obligations.
`full_port_complete=false`.
