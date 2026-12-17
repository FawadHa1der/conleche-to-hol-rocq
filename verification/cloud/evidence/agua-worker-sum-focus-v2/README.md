# Check one interpreter step at a time

Rocq spent the rest of the [original 300-second run](../agua-worker-presize-build-v1/README.md)
after the last tactic of go. The [first local split](../agua-worker-sum-focus-v1/README.md)
failed to match. The second version keeps the tail abstract before
evaluating the branch, five assignments, calls and stores. Each store
still requires successful expression evaluation and the actual bound
check. The recursion still uses the actual arguments, resulting heap
and remaining fuel.

The [focused compiler](verified.log) finished in 19.142 seconds,
including 0.707 seconds at the end of go. Its 6,712 inputs include
all 6,701 available objects from the original run. The [ordinary
build](../agua-worker-presize-build-v2/README.md) independently compiled
the same source. No diagnostic object entered the ordinary build.
Each diagnostic preserves its source, archived directory, tool returns
and independently verified command receipts. No partial certificate.
