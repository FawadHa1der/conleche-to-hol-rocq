# First bounded separation and computation replay

[Sources at 9238a9d2b](https://github.com/FawadHa1der/conleche-to-hol-rocq/tree/9238a9d2bc7fc727dedfe90ff89760f1b3896702/verification/cloud/lean4lean)
· [Results and replay instructions](../../lean4lean/bounded/README.md)
· [Command digests](result.json) · [Raw logs](logs.zip) · [Offline review](review.log)

The new driver used a fresh directory, Rocq 9.3.1, OCaml 5.5.2 and
Debian Stdlib 9.2.0. The 122 commands took about 268 seconds in total.
All 119 project libraries were built from source. They comprise 19
LeanPort and 100 Joint modules, overlapping the earlier 108-library
spectrum audit. The kernel checked 283 libraries including dependencies.
All 461 named Joint assumption queries reported closure. Seven files
emitted warnings concerning imports or natural number representation.

The kernel summary reports no axioms, type-in-type, unsafe recursion
or assumed positivity. Its additional category for inductives relying
on indices not mattering lists Corelib.Init.Datatypes.eq_true,
Stdlib.Logic.EqdepFacts.eq_dep and Corelib.Init.Logic.eq. The complete
summary is retained in the result and kernel log. This replay used
source and log hashes and timeouts. It did not repeat the older
resource-sampling protocol or certify the project's pinned toolchain.

The offline review verifies consistency of the archive with the recorded
inputs and commands. It does not rerun the prover or authenticate the
origin of the evidence. The result covers the declarative judgments
and raw relations in this source closure. Both release flags remain false.
