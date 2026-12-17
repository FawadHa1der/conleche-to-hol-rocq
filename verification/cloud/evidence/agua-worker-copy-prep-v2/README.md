# Load the reader from checker text and trace the worker's earlier reads

This joint compiler request extends the [first source selection](../agua-worker-copy-prep-v1/README.md)
before any compiler run. Both use the same 3,956 existing modules.
Adding fifteen more drafts to the first pass avoids a second staging and
origin review for nearly 4,000 modules. The [delta](delta.json) expands
as in [the original diagnostic](../agua-ordered-effects-v1/README.md).
Both dependency reports, all source pins, compiler receipts and object
digests still need validation. One successful diagnostic cannot replace
a recursive kernel check.

The [mapped reader](../../../../rocq/X64RomMappedPrep.v) uses the
complete checker text, relocation bounds and ABI separation to derive
the reader segment's bytes and placement. It keeps ReaderInputs and the
same continuation at the instruction before the first string copy.
The proof uses the checked sizes for groups 0–35 and two members
of group 36 to reach the block that contains the reader.

The [worker statement](../../../../rocq/AguaLPendingTempReadSites.v)
has the same pair of effect conclusions as the joint parameter proof.
The new local premises concern keys of fresh sort rows, guarded
memo and substitution slices, and level-list rows. They must still
be established in reachable worker states.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,956 verified reuses, 14 new successes,
3 direct failures and 21 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,139 files and the [origin check](check-origins.log) verified
3,970 successful compiles across 51,344 files.

The 45-second trial budget expired during the cursor read conversion
and the parameter-index proof. The binary child read failed to find a
packed-half subterm. The [log](driver.log) distinguishes both timeouts
from the rewrite error. No blocked source was counted as a failure
or as a checked module.
No new kernel credit is claimed. `full_port_complete=false`.
