# First vector store and the traversal tail

Continue the [successful Eq return](../x64-rom-eq-return-v3/README.md)
at offset 70 in rom_names_to. The new selection follows the first
store through the bounds comparison and then the next fuel test.
It keeps the interner exhaustion path. The tail can also exhaust
or jump to the next call with the observed argument registers.

The source lemma specializes the inlined checked_vector suffix for
every source depth. Its recursive call is explicit. The caller
premises and the rest of the traversal remain open. Compiler and
recursive checks are pending.

The [plan](retry-plan.json) rehashes all 1,683 sources and reparses
7 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

The [independent byte check](vector_bytes.py) matches the 166-byte
wrapper in the pinned ELF to the Rocq literal and the linked block
at offset 993. All [17 instruction widths](inspection.json) agree
with the whole layout, including the store at +109. All three
relative branches land on their corresponding symbols. Reproduce
with `python3 -B verification/cloud/evidence/x64-rom-eq-vector-v1/vector_bytes.py`.
This establishes the bytes and offsets only.
