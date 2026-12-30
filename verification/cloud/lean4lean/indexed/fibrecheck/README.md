# A certificate can miss a change in computation

> **Follow-up.** [Reach](../reach/README.md) recovers the exact
> generated boundaries and proves typed unfolding for arbitrary
> applications. A different counterexample is reachable and has a
> well-formed predecessor. Its full certification remains open.

The first question in [ADVANCE](../ADVANCE.md) has a negative answer
for an arbitrary certified prefix. The stronger question for prefixes
generated from empty remains open.

[Exposure](Exposure.v) starts from the generated two-constructor family.
Write P for its left fibre and L for the constructor of type P. Keep all
four signatures and both recursor equations fixed. Replace the family row
by a definition whose body ignores the index and returns Sort 1. The
four-row reader ignores this change of kind and body. Both tables satisfy
the same `certified` judgment, with the same injective model, and they
give the same inferred type P for L. Only the second table unfolds P to
Sort 1.

[Rows](Rows.v) checks each request separately at fuel 8.

| Request | Generated table | Changed table |
|---|---|---|
| Axiom with type L | ExpectedSort | Accept |
| Opaque value Sort 0 at P | TypeMismatch | Accept |
| Opaque value (λx : P. x) (Sort 0) at P | TypeMismatch | Accept |

[Separation](Separation.v) uses uniqueness of typing in that model.
P is a proposition. Its inhabitant L cannot be a type, and Sort 0
cannot be one of its proofs. Inversion of the application recovers the
same impossible argument judgment. All three fresh rows scan, and
structural reconstruction succeeds. No resulting history is well formed.
Further successful ordinary batches at any fuel cannot repair it.

[Origin](Origin.v) proves the changed table is unreachable from empty
by any interleaving of `check_declarations` and `admit_inductive`.
Every successful inductive block contains an actual family. Ordinary
batches prepend plain rows and never remove that family. The changed
table contains a recursor but no family. This construction therefore
leaves soundness from empty undecided.

## Next step

[Counts](Counts.v) proves that a successful derivation emits one
recursor per family, each recording the number of families as motives
and the total number of constructors as minors. Use this to show that
a successful scan consumes exactly the generated block. Both supported
projectors require one motive. Its minor count determines the remaining
width. Then generalize [transparent_rule](../PrefixMatchDelta.v) from
the four fixed block shapes to reachable, readable tables. The intended
conclusion is that each executable unfolding has a recorded equation.
The full admission theorem will still need other reduction and
conversion cases.

## Replay

Run from `verification/cloud/lean4lean`. The [archive](../../../evidence/lean4lean-fibrecheck-v1.json.xz)
contains the ordered source and object hashes, compiler logs, previous
Verdict review and both recursive transcripts. The first check covered
the four modules at `0b1d2ea63` and 391 libraries. The second included
Counts at `57a0e2c71`, reused the compiled dependencies and checked all
393 libraries recursively. These were overlapping checks on one host
with Rocq 9.2 and OCaml 5.4.1. The five modules have 31 closed queries.
Both checks report no axioms, type-in-type, unsafe (co)fixpoints or
assumed positivity. This is a single build with two target sets.

Use the LeanPort checkout at `5aaf5789ca978a823f2bca76d8882281b61cdf79`
for local source comparison and an optional fresh replay. The first
two commands review existing records. The third needs a nonexistent
output directory and the matching toolchain.

```sh
python3 -B indexed/fibrecheck/replay.py
python3 -B indexed/fibrecheck/replay.py --lean-root "$LEAN_ROOT"
python3 -B indexed/fibrecheck/replay.py --lean-root "$LEAN_ROOT" --build "$NEW_DIR"
```

Keep `full_port_complete=false` and `proof_acceptance=false`.
The paused 195-target audit is separate.
