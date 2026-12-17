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
