# Successful HOL producer and auditor portable bytes

Concatenate exactly part-000, part-001 and part-002 in that order. The result must
be 150222118 bytes with SHA256 d15b190d7c044fce204a8f98098e54c5a2d188a3f89912294ac73a829f993308.
The parts manifest gives every part hash and the exact reconstruction contract.
Do not treat a decompressor exit status alone as independent verification.

The actual independent decoder session87689 collected exit0 and verified all1645
members (642351669 payload bytes), full tar metadata/padding and the single gzip
envelope. Root's separate metadata review verifies complete tool collection,
receipt/resource/output evidence, all raw part hashes and ordered concatenation.
Independent actual output review passed92 checks; root confirmation is
`../../hol-remaining100-success-portable-root-confirmation-v1.json`.

This archive deliberately excludes the old failed-auditor whole archive and its
redundant three parts. Its explicit external legacy dependency is retained in
../hol-completed-audit-portable-parts-v1 with its own parts manifest and accepted
root review. Preserve those three parts and that manifest, or the exact old whole
archive. This new archive does not claim standalone full prior evidence closure.
No mathematical acceptance changes; original42729's lost terminal/parent exit
remain lost. Compiler admission and full_port_complete remain false.
