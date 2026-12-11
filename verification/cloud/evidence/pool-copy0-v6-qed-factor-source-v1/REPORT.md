# PoolCopy0 first-Qed source candidate

Diagnostic42707 hit the unchanged300s cap (command exit-15,300.1148986480039s,908070912B peakRSS). Log SHA3a5daa0cfe11d84cf089b71a658e3aa2521ad977e92bc177ddc48b64a1fe29d0 ends after Chars3177-3239, immediately before first Qed at3240-3244/line65. No Qed timing is present. The delay is at this checking/finalization boundary; its precise cause is unproved.

The candidate modifies only the first Proof...Qed body. The imported header, first statement and every byte after the first Qed (second statement/proof, End, assumption prints) are preserved. No canonical source changed. Source/statement/model weakening, admissions, axioms and checking bypasses are absent. This is uncompiled, unaccepted source.

The old proof substituted alloc0Q/alloc0Mem state terms before dependent operational case splits. The candidate keeps mid/values abstract through execution reasoning. Four ordinary abstract-closed opaque cuts, introduced before Lookup/Run, cover generic CallSeq over arbitrary interpreter/state/tail, generic LoopSeq over arbitrary interpreter/state/loop, and singleton-setLocs frame/model projections. Error/non-Normal branches remain; only the existing actual loop-success theorem supplies Normal. Existing opaque exec_unroll transports step to exec at the same fuel. Returned/Memory/Locals rewrite only final postconditions, avoiding global subst mid/values.

This is a plausible conversion-sharing change, not a proved diagnosis or measured speedup. Every abstract cut and final theorem still undergoes ordinary kernel checking; a cut could merely move the slow boundary. The next fresh isolated -time test must use the same586 dependency objects and300s/4GiB/7GiB policy, with no reuse for proof credit.

Twelve source conservation checks passed. Four immutable semantic source files were hashed. A preliminary metadata report sought generated checker source at nonexistent rocq/AguaCheckerSourcePart041.v after writing the candidate; its exact failure is retained. The corrected report makes no generated-source reread claim and leaves candidate bytes unchanged. No compiler, runner, process scan or proof job was executed here.
