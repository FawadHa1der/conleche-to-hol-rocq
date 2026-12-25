# Reading the least prior dictionary from LeanPort requests

[SliceFast.run](SliceFast.v) takes fuel, the old environment and
raw requests. It returns the prior names, the inferred domain tree
and the actual extended environment. The old name list previously
required by [mixed-prefix admission](APPEND-PICK.md) is now an output.

For every candidate output table, [SliceFast.exact](SliceFast.v)
proves that some such result exists if and only if both conditions hold.

* Some dictionary and domain satisfy [AppendPickBatch.grammar](AppendPickBatch.v).
* LeanPort's `check_declarations` at the given fuel accepts the raw
  requests in the original table with that exact output.

The proof works with an arbitrary mixed table. Unrelated rows can
be unreadable or cyclic. Each selected forwarding body applies a word
of unary calls to its bound variable. All selected functions use one
common domain, a finite arrow tree with bottom at its leaves.

## Why the choice of names is forced

[SliceNames.snoc](SliceNames.v) characterizes appending a name.
Its first visible row must have the expected form and all children
must be in the previous dictionary. The name must be fresh in that
dictionary. A second binding deeper in the table cannot repair a
bad first hit.

[SliceRaw](SliceRaw.v) separates request syntax from public checking.
The syntax may refer to the combined vocabulary, including new titles.
At admission the checker sees the actual chronological prefixes.
A forward reference to a fresh future definition cannot be resolved
at the earlier prefix. Freshness and reserved-name checks remain
part of public admission.

1. [PickBatch.hint](PickBatch.v) decodes the reversed request list.
   For a nonempty batch the last request supplies the lambda domain.
   The empty case uses leaf zero and needs no old names.
2. [SliceGrow](SliceGrow.v) sweeps the distinct old keys. Append a
   key when the extended list passes the prefix reader. One sweep
   extends any readable prefix whose last row was enabled at its
   start. Induction on an arbitrary successful dictionary proves
   coverage after d sweeps for d distinct keys. This is at most
   d² prefix attempts. Each attempt does real reading and lookup,
   so this count alone gives no quadratic time bound.
3. [SliceDemand](SliceDemand.v) extracts old call targets from the raw
   bodies, excluding titles in the batch. [SlicePrune](SlicePrune.v)
   scans the grown list backwards. On a wanted name remove all of
   its occurrences from the demand list, add its children and retain
   it. Each child is earlier in the list, so no skipped name will be
   needed later in the scan. Return the retained names in their
   original chronological order.
4. The old mixed-prefix reader checks the proposed dictionary and
   the actual requests. In particular, encountering a missing name
   while projecting calls cannot by itself authorize the batch.

For a successful run, [SlicePath.graph and mandatory](SlicePath.v)
give three equivalent tests for a name.

* It occurs in the returned dictionary.
* Some request root reaches it through first-visible old bodies.
* Every grammar witness contains it, even with another domain.

The result is duplicate-free and least by **inclusion**.
[AutoPrior](AutoPrior.v) provides a reference search over lengths and
ordered subsets. [SliceFast.reference](SliceFast.v) proves agreement
on the domain, table and prior names up to permutation. The checked
[order example](SliceCases.v) returns `[p,q,r]` and `[p,r,q]`.
Only the dependency order is forced.

## What is preserved

[SliceFast.fuels](SliceFast.v) supplies a unique public admission
threshold after success. At all fuels at or above it the entire
answer is unchanged. Below it the reader returns no result. The
threshold is zero exactly for an empty request list.

[AutoPriorScore.invariant](AutoPriorScore.v) compares recognized
dictionaries across environments preserving prior hits. Two in-range
words spelling the same names have the same evaluation cost and
the same native failure offset. [AutoPriorEval](AutoPriorEval.v)
transports the weak-head result for local programs and, in the
blocked case, bare constant arguments.

[SliceEnd.raw](SliceEnd.v) preserves every old successful lookup.
Given chunking and certification of the old prefix it produces an
extended certificate. For an in-range word on a local argument
that passes the public call check it supplies [PickTyped.behavior](PickTyped.v).
[SliceEnd.old](SliceEnd.v) preserves local-program evaluation at
every fuel and mode on **any** previously recognized slice,
including ones omitted from the chosen dictionary.

## Counterexamples and limits

* [AutoPriorTests.opaque_header](AutoPriorTests.v) checks a publicly
  admitted assumption followed by an accepted call to it. No prior
  forwarding grammar can witness that request at any fuel.
* [AutoPriorEval.changed](AutoPriorEval.v) checks a bare constant
  argument whose normal weak-head observation changes from
  `Reject UnknownConstant` to success after a fresh installation.
  Prior successful lookups are preserved. A missing lookup may change.
* [SliceCases](SliceCases.v) checks a shadowed cycle in both orders,
  a transitive dependency, two fuels, and an unrelated active cycle.

The [arbitrary-program typing construction](../arrows/Universal.v)
still assumes a well-formed environment with the required selector
equality. The new reader discharges the old name and domain inputs
for a real declaration grammar. It supplies neither an unrestricted
typing theorem nor public admission of a hostile selector.

## Independent controls

Run `node sweep-prior.mjs` and `node prefix-closure.mjs` here.
The [sweep experiment](sweep-prior.mjs) compared 408,000 projected
cases against 13,056,000 order and domain tests. Of 52,418 successes,
2,477 would be missed in one sweep, 22,798 would retain unnecessary
names without pruning, and 3,272 admitted distinct minimum orders.
The older traversal compared 139,944 cases to 2,239,104 order tests.
The projections model name checks over finite alphabets. The Rocq
theorems above refer to actual LeanPort declarations and checking.

A separate [direct generator](slice-cases.mjs) covers all 23 plane
binary arrow shapes with one through five bottom leaves, including
both associations of three leaves. For each domain it checks two
public prior orders with an unrelated assumption, the exact appended
table, typing and evaluation of a shared named word, reversal of
the two new requests, a collision with the unselected assumption,
and fuel one. Both [direct checks](slice_examples.txt) passed all
322 closed examples and recursive replay. These import LeanPort
without the Joint reader, so they independently test the concrete
checker behavior underlying the correspondence. They do not check
the reader implementation itself.
