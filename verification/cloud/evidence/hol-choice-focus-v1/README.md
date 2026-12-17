# Choice tactic diagnosis on row 153

Both runs link the pinned 24-object foundation and run its initializers
from scratch. The same three proof slots are instrumented in the staged
[version 5](../hol-rows-111-166-v5/README.md) source. Neither run is
eligible for registration. The optional longer modes were not run here.

| Run | Focus time | Slot 153.2 | Diagnostic exit |
| --- | ---: | --- | ---: |
| [choiceB](choiceB.log) with the original grouping | 30.131 s | Four goals for two branches | 2 |
| [choiceA](choiceA.log) with grouping after CONJ_TAC | 30.462 s | All three slots passed | 0 |

The compile/link and execution commands exited zero in both trials.
The diagnostic separately checks each proof result. In B, slot 153.1
passed, 153.2 raised `seqapply: Length mismatch`, and 153.3 was blocked.
In A, all seven traced THENL applications had two goals and two branches.
The two added parentheses in SOURCE_NONEMPTY_INHABITED keep the subsidiary
tactic in the intended branch. The acceptance path has no tracer or
guard. It still needs a full replay and an independent check.

The [audit of A](choiceA-check.log) and [audit of B](choiceB-check.log)
reconstructed the inputs and command receipts. Each trial started with
268 pinned inputs and ran with a 1 GiB RSS bound and 7 GiB reserve.
This small diagnostic uses a 2 GiB disk floor. Larger replays retain
their 8 GiB floor. The [regressions](tests.log) include a byte check
against the old draft and the reversible historical tactic edits.

[Checksums](trials.sha256) cover the two diagnostic scripts, both
pre-edit production scripts in gzip form, and [both full trial
trees](trials.tar.gz). The archive was compared to disk. To inspect
offline, verify the checksums here and extract the archive in an empty
directory. The original command paths are under
`/workspace/.proof-native/hol-guarded-tail`. To recheck in that original
layout use the pre-edit scripts from commit 256e7de19 with the pinned
prerequisites. Run `python3 -B check_choice.py --repair --check choiceA`
and `python3 -B check_choice.py --check choiceB` in the diagnostic directory.
The latter must exit 2.

`proof_acceptance=false`, `full_port_complete=false`.
