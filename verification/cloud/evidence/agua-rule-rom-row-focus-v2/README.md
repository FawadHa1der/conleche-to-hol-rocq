# Row proof diagnostic 2

The [checked receipts](verified.log) bind this proof-only variant
to the [sixth build](../agua-worker-first-miss-build-v6/README.md).
The diagnostic checks imports and the source against 6,789 prior
objects. It cannot supply an object for reuse or a kernel result.

Introducing the index and its bound explicitly closed the `Same`
goal. Compilation and the trailing assumption query passed. The full
selection must recompile the row and check its dependent proof.
