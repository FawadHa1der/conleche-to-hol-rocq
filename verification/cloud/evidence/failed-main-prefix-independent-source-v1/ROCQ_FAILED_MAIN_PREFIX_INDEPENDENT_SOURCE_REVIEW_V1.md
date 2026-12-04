# Failed-Main closed-prefix implementation V1: independent rejection

The frozen candidate `b01a2cdbf13974c49c5124be26f7b4ce66a112e36b2791dc5849f8bff81a7c4e`
is **not cleared for actual preparation or execution**. Three source-level gaps
were reproduced with isolated synthetic histories. All eight candidate files
remain byte-identical to the source freeze. No actual proof generation, prefix,
object, native output, resource state, compiler, dependency tool, kernel or lock
was read or used by this review.

1. **Original launch option aliases are lost before terminal validation.**
   `verify_failed_origin` retains the producer token through `owned_argv`, but
   canonicalizes the other parsed paths without first binding their lexical
   spellings. The independent fixture replaces the launch's `--plan` with an
   alias to the canonical request plan, then retargets that alias to a different
   same-byte plan after the second recursive origin verification. Validation
   succeeds, and the alias is absent from `audit.bindings`. This independently
   reproduces the author's preserved diagnostic. Validate and bind the parsed
   launch request before canonical comparison; preserve the actual request
   and all historical paths without rewriting them.
2. **New successful raw runner records are not reconstructed strictly.**
   `verify_commands` uses the historical `main.check_receipt`, which enforces
   command/input/output linkage, successful integer exit and resource policy,
   but does not validate the new request/receipt's entire runner schema. After
   rehashing only the new receipt's request, result and environment-result
   links, thirteen malformed variants reach `execution_evidence_verified`:
   receipt schema `true`, `1.0` or absent; request schema changed; receipt/request
   scope changed; request status already completed, exit `false`, or failure
   populated; receipt start timestamp differing from its request; unknown
   request/receipt fields; and an extra raw evidence file listed in the receipt.
   Add a new strict wrapper for this generation's literal pinned-runner
   request/receipt/key sets, startup state, timestamps and five raw members.
   Keep the historical helper and its already-anchored historical contracts
   unchanged. A boolean successful exit and boolean RSS cap were correctly
   rejected by the existing checks.
3. **The private runtime directories may relocate outside the new build.**
   Replacing prepared `runtime-home` with an alias to a separate empty directory
   leaves the request/preflight anchors unchanged. Both the producer and the
   completed auditor accept the generation. The frozen design addendum calls
   for fresh build-local private HOME/TMPDIR; checking emptiness alone does not
   enforce that requirement. Require both nodes to be actual directories at
   their designated build-local paths, reject aliases, and retain their
   identity/topology/empty-inventory observations before and after execution.

The remainder of the source design was reviewed across the common validator,
producer, completed auditor, fixture support and three test files. The source
keeps preparation and execution separate, reconstructs mixed copied/compiled
historical lineages, retains the full failed suffix and failure receipt,
streams the archive without extracting it, excludes repaired working-tree
labels from historical receipt inputs, performs two fresh dependency commands,
and uses the exact selected environment and ELF tool policy. Its new command
policies are 120 seconds/1 GiB for each dependency command and 3600 seconds/16
GiB for the recursive kernel, each with 7 GiB reserve. Its final observer
rejects independent late kernel-content, prefix-membership and same-byte tool
alias attacks after the final source-guard callback. The author results report
44 common/resource and 21 producer/auditor tests passed; these 65 tests were
reviewed as recorded evidence, not claimed as an independent rerun.

The independent run comprises 22 diagnostic cases: one valid baseline, thirteen
malformed-record acceptances, two malformed-record rejections, two runtime-HOME
alias acceptances (producer and auditor), three terminal-mutation rejections,
and one original-launch alias acceptance. Reproducers, malformed record
snapshots, results, the author diagnostics and exact candidate source snapshots
are retained under `evidence/failed-main-prefix-independent-source-v1` and its
manifest. The temporary fake generations were removed after the checks; none
is a proof object or reusable certificate.

A separately named correction and source freeze should address these three
gaps together, then repeat the pure adversarial checks. This rejection does
not alter the old 573/f8ec/d739/5172 contracts, the preserved failed Main
generation, the current 694-source work, or any accepted historical evidence.
`proof_acceptance`, `full_port_complete`, and `usable_as_origin` remain false.
