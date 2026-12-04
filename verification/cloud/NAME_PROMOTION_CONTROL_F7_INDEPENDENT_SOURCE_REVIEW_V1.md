# F7 independent source review

The five F7 modules are clear within their stated source-only scope. I found no
blocking statement or control-flow issue. This review does not report Rocq
parsing, elaboration, tactic execution, compilation, kernel checking, or an
assumption audit. All 23 scripts remain proposed proofs. F8 and F9 still require
separate authorization and development.

I read all 653 lines, every new transparent predicate and proof, and the actual
`AguaL.invoke`, `step`, `exec`, `setLocs`, `localsInit`, `retVal`, `invoke_body`
and `invoke_locals` definitions and lemmas. The public entry results start with
the actual finite successful invocation and exact relevant function lookup(s).
Their premises do not include a recursive semantic callback, child denotation,
typed endpoint, guessed final heap, final well-formedness, or physical frame.

The interpreter restores the caller's locals after each invocation, then its
Call statement assigns the raw returned list with `setLocs`. Missing elements
use `W 0`; excess elements are ignored. F7 retains that behavior explicitly.
It derives the outer and arm singleton returns from their literal Return
statements, while leaving the nested child lists arbitrary. This matters
because `invoke` itself does not validate function parameter/local counts or
return arity. The full literal equalities separately retain the exact two
declarations' parameter/local counts.

The outer trace preserves the zero-source-fuel guard before the persistence
test. Its persistent branch returns the original handle. Its memo-hit branch
records the actual value load from the state after the first find. Its miss
branch records arm, second find, and put in that order, with the actual successor
states and heaps. Both the found flag and slot for put come from that second
find. The first probe slot is not reused as a stable premise. The actual put
lookup exposes its zero-found fresh block and nonzero-found skip, followed by
the literal value tail when the preceding signal is Normal. A possible actual
non-Normal fresh-block signal is retained conservatively; F7 does not assume
normal completion of growth or an invented value-write endpoint.

`PNCall`'s caller-local equality is derived with `invoke_locals`. The saved-call
lemmas preserve precisely the locals outside each destination list. The arm
result is assigned to local5, probes assign locals2/3/4, and put assigns only
local6. Thus put cannot replace the outer returned arm result. In the string
and number arm branches, payload reads occur before the recursive call and
only depend on heap/tier/index, not on the newly assigned payload locals.
Caller-local restoration plus the destination list preserves offset/length or
the number word across the recursive call. It is a local-variable fact, not a
pool-byte or heap-frame theorem.

Interpreter fuel is a natural number: each public finite decomposition derives
`fuel = S rest`, and its immediately nested calls use `exec p rest`. Source fuel
is a separate word. Only promote_n subtracts one after the nonzero check. The
unsigned range proof derives a nonwrapping predecessor; pn_arm passes its own
source fuel unchanged to the recursive parent call. The anonymous body makes
no parent call and has no positive source-word-fuel guard. Its zero-remaining
specialization is conditional on an actual successful anonymous execution;
it does not construct success or conflate source zero with interpreter zero.

An independently written constructor token cursor consumed complete terms,
expanded all named control/read expressions, and reproduced both full
Fn1307/Fn1347 trees from four specifically authorized generated source files.
It reproduced all six syntactic successful paths, exact calls and assignments,
zero-guard placement, one source decrement, unchanged-fuel arm recursion,
second-probe arguments and Fn1311's exact entry guard/skip/value tail. The
generated files were read only through canonical regular nofollow paths,
hash-pinned to the frozen controls, and copied/read back as plain snapshots.
This is an independent finite syntax model, not the Rocq parser or a proof of
the Lean-to-Rocq generator. Selected explicit AguaL/X64CompilerBin constructor
qualifiers normalize to the imported names using a finite map. Other qualified
constructors are rejected.

The first independent checker stopped because it had not yet modeled those
explicit qualifiers (`AguaL.FunDecl` versus `FunDecl`). Its source, copied inputs
and exact observed refusal were retained in the v1 evidence directory. The v2
checker adds only the explicit qualifier map and an additional rejection case;
it does not change a candidate file. All 30 source checks passed, including
eight malformed-constructor and three unsupported-import cases. No proof job
failed or ran in either checker attempt.

The independent dependency reconstruction checked every one of the 871 sources
and all 8,554 local edges, the exact target-derived order, and all source hashes.
It preserves all 865 previous rows, their entire order prefix, targets and
hashes, adding five new modules and generated Part042. Part042 was already in
F6's root-pinned input set; its dependencies were already in the base closure.
All 1,095 F6 root controls remain in the 1,104-control author map. Both prior
baseline repairs match their exact frozen single replacements. All new
statements, source snapshots and Print Assumptions targets match their freeze;
no admission/axiom/parameter or unchecked-cast escape was found in the new files.

In total, 1,128 distinct source/control files were hash-checked and rechecked
with retained identity observations. Eleven historical upstream source paths
were authenticated through the matching complete repository census snapshots;
this review did not reobserve those current upstream paths or inode identities.
The remaining 1,093 original author-control paths were read directly, including
only the four explicitly authorized generated sources outside the repository.
No built object, installed proof-tool prefix, runtime process, lock, archive or
native/HOL/Rocq command was read or executed.

During review root reported another actual failure in the earlier
PersistentOps source. The exact `805e7aaf...` baseline was immediately preserved
as `PersistentOps-805e-baseline.v` with its original identity and hash. F7's
frozen plan and pins still select that historical source. This review grants no
compiled acceptance to it, and a later repair must be propagated through a
separately versioned future plan. The current F7 maps were not retargeted.

F8 simultaneous semantic correctness, F9 initialization/clear/four-store lifts,
allocation/capacity/termination, exact AM/error correspondence, physical scratch
and pool frames, native/HOL/x64/ABI/ISA correspondence and the final full-port
audit all remain open. Source clearance is subject to root disposition and
separate actual dependency, compilation, kernel and assumption checks.
`proof_acceptance=false` and `full_port_complete=false`.
