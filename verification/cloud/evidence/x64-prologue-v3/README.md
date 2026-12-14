# Prologue compile and CALL diagnostics

The incremental Linux build reached 391 of 399 modules, including the two
repaired proofs and X64EnterPrologueBytes. The next command failed at
X64CheckerCallBytes on ambiguous list concatenation. Its build archive
retains the failing source, logs and receipts. No recursive kernel check ran.

Short standalone diagnostics then caught an ambiguous comparison, two
20-second stops at the final conversion of the CALL postcondition, and a
frame rewrite that inferred the state before the register saves. The next
revision disambiguates the scopes, separates the generic stack write and
return PC normalization, and supplies the exact saved state. Isolated
compilation succeeded for X64CheckerCallBytes, X64CheckerCallInput and
X64CheckerCodeFrame after these changes. The complete combined theorem
still needs a recursive check.
