# Linux HOL Light stage 2 review

The [component review](component-review.json) accepts the 31-source
mathematical extension of the Linux342 replay. Its 373 mathematical sources
are distinct from the 463 units registered by the OCaml runtime. The latter
include support and control units. The historical servers and fork protocol
are outside this result. Full-port completion remains false.

The runtime executed in 495.17 seconds and had 371,269,632 bytes of sampled
peak group RSS. The [runner](../../replay_hol_stage2.py) checked the original
tool and input hashes, all 39 command receipts and output chains, the exact
ordered registry growth from 428 to 463 units, and the complete initial and
final state records. All 31,626 retained baseline rows matched the accepted
prefix. The three source axioms, 34 ordered rewrites, 1,958 prior definitions,
72 type operators and 2,096 prior constants were preserved.

The ML audit rejected open hypotheses on exports, declarations and witnesses.
These paired rows do not serialize a separate hypothesis list. The independent
review checked the producer and the raw conclusions. All 146 export pairs
and 37 declaration pairs match up to bound names after the seven checked
parser-generated type renamings. The [previous diagnostic](../hol-linux-stage2-single-v4/README.md)
explains the two recursive scopes. Each rebind uses exactly three occurrences
of the same free head at the full registered type. No specializations or
merging of variables are allowed. All 46 witnesses are closed.

## Registration review

The original result and audit retain their pending-review flags. The separate
[registration check](registration-check-1.json) and component review record
the subsequent decision. [check_hol_stage2_delta.py](../../check_hol_stage2_delta.py)
locates all original named quotations in the staged sources and the audit
tables. It checks the 18 direct equations and 19 recursive specifications,
including the choice predicate and the encoded constant name. It accounts
for 48 primitive definitions, 54 constants and three nullary type operators.
Five generated constructors, their five public aliases, six representation
maps and the source_hRun relation account for the remainder beyond the
37 named declarations. [hol_stage2_inductives.py](../../hol_stage2_inductives.py)
builds the expected closure and nine inductive witnesses from the source
specifications and checks their typed syntax. The other 37 witness rows
match the declarations.

The raw logs are preserved in build.tar.gz. Recheck the extracted build
from the repository root using the runtime log path below.

```sh
python3 -B verification/cloud/check_hol_stage2_delta.py \
  /workspace/.proof-native/hol-linux-stage2-single-v5/evidence/20261214T171847-22667243c7aa410dabe78ec095f0db56/command.log
```

The reviewed stage2-result.json SHA-256 is
`6a445fab5ecfa5f3a8508993cdea4f34048fac7c0289f87c4598b85b8ffb1e2c`.
The next replay must reproduce this predecessor's audit, authenticate its
command chain and replay its mathematical state before any stage 3 load.
