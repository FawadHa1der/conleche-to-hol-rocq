# Linux HOL Light stage 3

The [component review](component-review.json) accepts 32 further mathematical
sources following [stage 2](../hol-linux-stage2-single-v5/README.md). The
accepted mathematical prefix is now 405. OCaml registered 499 units including
the support and audit code. The persistent servers, upstream correspondence
and final port remain outside this component result.

## Checks

The [runner](../../replay_hol_stage3.py) verified the stage 2 result and
object chain. It re-executed the predecessor proofs in the same fresh
process as the extension. All 40 commands passed, including 37 compiles,
linking, registry inspection and live HOL execution. The live command took
530.79 seconds with a sampled group peak of 393,736,192 bytes.

The [registration check](registration-check-1.json) reproduced the full
ordered audit from the raw log and the reviewed predecessor. It bound all
129 exports and 19 declarations to named original quotations and compared
all 19 primitive bodies with the source equations. These comprise 15 direct
definitions and four recursive specifications using choice. The
[checker](../../check_hol_stage3_delta.py) also matches the staged source
bytes and rendered controls, the prior 31,626-row prefix and the registry.
An independent review of the raw terms found only bound-name differences
in 14 pairs. All hypotheses and free variable counts were zero. The review
also confirmed the full signatures and choice predicates of the new heads.

The three axioms, 34 rewrites, 75 type operators, 2,006 earlier definitions
and 2,150 earlier constants were preserved. The final state has 2,025
definitions and 2,169 constants. The build archive retains the original
pending-review state and the log. The separate review records acceptance.

## Remaining recursive promise proof

The [inventory](knot-inventory.json) matched the source hashes for all
1,417 entries in the [dynamic knot plan](../../../logs/hol-native-dynamic-knot-restoration-plan-v1.json).
The first 64 are present in this registry. The remaining 1,353 comprise
1,146 historical prerequisites, 194 source-only prerequisites and 13 targets.
The recorded OCaml dependencies are available in order starting with
`Source_shift_pi`. Logical quotation dependencies, name conflicts, proofs,
registrations and final correspondence need separate checking. This is
a count for that one chain. It cannot measure overall completion.
