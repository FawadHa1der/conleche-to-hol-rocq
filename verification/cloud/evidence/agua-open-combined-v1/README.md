# Combined open-worker follow-up

The [plan delta](delta.json) uses the [request plan](../agua-elf-request-rows-v1/plan.json)
as its base. The 71 roots retain all 6,199 inputs from the
[open-worker selection](../agua-open-startup-all-v1/README.md). Exactly five
files are new. The combined graph has 6,204 modules and 81,157 imports.

This is a compiler diagnostic. Three new targets are proposed.

* AguaLPendingPinSeven checks the anonymous-name insertion against
  the empty slot from the preceding actual lookup. It leaves two name
  and five level insertion cases.
* AguaLPendingSliceDirect reduces twelve of the 28 outstanding call
  owners to a cursor condition at reachable entries. The other sixteen
  cases and the entry condition remain explicit.
* AguaLELFBufferedTrace links the loaded caller and checker to both
  returns under a foreign execution prefix. It relates status zero to
  the seven requested bytes of the accept line. The redirected witness
  uses two existing return instructions. It exercises control flow
  without a write or process exit.

These files are drafts until compilation and recursive checking.
None closes the full source or machine correspondence.
`full_port_complete=false`.

**Three source errors.** [The closed run](verify.json) matched all 6,199
prior compiles. SliceCursor compiled. SliceDirect could not unfold
the opaque word bound, PinAnon projected a bit instead of the whole
word and BufferedTrace resolved the address type instead of the layout
function. PinSeven was blocked. The [independent check](check-origins.log)
verified the 6,200 successful markers. The [second selection](../agua-open-combined-v2/README.md)
addresses these three errors. No recursive check ran.
