# Specialize the recursive simulation to numeric internal calls

The [reader](../x64-rom-copy-loop-v9/README.md) reached the first
string interner. Prepare a general lemma for named callees with
register arguments. Preserve the whole memory relation and the
return address while hiding the text, then use the compiler theorem
for this internal name, the loaded simulation and numeric execution.
Keep all four exits. This does not rule out resource exhaustion.

The [plan](retry-plan.json) rehashes all 744 sources and reparses
2 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 744 compiler results across
9,031 files. There were 742 matching reuses and 2 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 1,546 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

X64NumericInternalCall.internal_call combines the full recursive
compiler simulation with the loaded-code and numeric-step results.
Its start is a function label in the provided image. The physical
machine executes from its current bytes. The lemma handles register
arguments and uses the established heap, stack, ABI and fuel
conditions. Its postcondition still depends on all callee exits,
including exhaustion. It does not yet specialize these conditions
to the current reader or prove success of intern_nstr.
These additions await recursive kernel checking. `full_port_complete=false`.
