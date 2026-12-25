# Named forwarding and the arbitrary-arrow program machine

The two earlier analyses now agree on the **entire residual word**.
The direct analysis also works when the hidden part of the word
has no dictionary. Admission from the empty environment gives a
structural reason why we can use a binary cost table in place of
an expansion trace. The [binary spectrum](../count/README.md)
uses this to classify which lengths are possible.

## What is counted

For a word w of LeanPort names, wrap w x nests zero-level constant
applications around x. Inspect only the outermost name. A recognized
definition has a lambda body sending its variable through a word u.
Replace the name by u and charge one expansion. A recognized
assumption stops with the current word intact. Absence, an outside
declaration, the end of the word and a cycle have separate meanings.
Binder names, binder information, hints and types need not agree
between forwarding rows. See [HeadScan](../head/HeadScan.v) for
the precise grammar and [the direct proof](../head/README.md)
for termination of the decision procedure on arbitrary raw tables.

[Agreement](Agreement.v) assumes NeutralRead.accept and an in-range
word. For indexed cost d and residual r, HeadDecide.decide on the
spelled names produces a trace of length d and precisely the spelling
of r. If nonempty, its first name resolves to an assumption. The
converse, every finite scan budget and invariance under changing
valid dictionaries are proved. MixedFast.run supplies the dictionary
for the inferred case. [Interface.compare](Interface.v) proves
agreement with **both** Boolean results of MixedProbe.run even when
the prior was supplied externally.

## What successful admission buys

[Chronology](Chronology.v) follows the real infer_step recursion,
including arguments, let values, domains and projection targets.
Successful inference or checking establishes that every written
constant and projection owner in the expression is present.
Successful admission installs a fresh name. The type and optional
body have their explicit references in the old environment. These
claims concern explicit syntax. They do not bound internal lookups
for literal interpretation or certify the semantics of the checker.

Give each first-visible name its one-based position in chronological
order, with zero for a missing name. After any successful
check_declarations from empty, every recognized forwarding edge
strictly decreases that position and reaches a present name.
[RankPaths](RankPaths.v) and [Admitted](Admitted.v) imply that
a forwarding cycle is impossible there. Every encountered missing
name comes from the query. Other reductions may still diverge.

After a successful extension of any prior, resume the scanner on
the previous residual, retaining its prefix of expansions. A finite
decision changes exactly when a formerly missing residual head
becomes a forwarder. Installing an assumption at that name can
change the observed result while leaving the trace and residual
unchanged. The examples before, same_trace and changed_trace
separate these possibilities. An infinite forwarding path persists.

In an environment admitted from empty, one successful check of
wrap w x suffices to stabilize the named decision and endpoint on
all subsequent accepted extensions. [Stable.checked](Stable.v)
goes further when the classifier gives an answer. At **every fuel**
the actual public weak-head result agrees before and after extension,
even when x is replaced by any local program encoded with body.
The initial check establishes the names. It supplies no typing
judgment about the replacement program.

## Halting and the limits of the classifier

[Release](Release.v) transfers any path ending in the empty word to
the labelled program machine. It gives the exact method answer at
every positive fuel and either policy, plus the public image for
supported local programs. The proof depends only on the visited
rows. No installation hypothesis or uniform binder domain is needed.
For an emitted local program, success at some public fuel is
equivalent to a prefix shorter than the normal round limit and
weak-head halting of the erased source.

[Observe](Observe.v) handles arbitrary raw environments. For every
closed source and every choice of per-binder arrow labels erasing
to that source, the following table describes success at some
normal-policy fuel. The output theorem requires a supported local
program. The closed encodings used by the probe satisfy that premise.

| Verdict | Success | Possible answer |
|---|---|---|
| Pass | Exactly on halting sources | The local weak-head image |
| Hold n t | Always | The argument still wrapped in n followed by t |
| Fail | Never | None |
| Undecided | Outside the theorem | Requires further checker analysis |

The exact undecided case is a finite, in-budget residual whose head
is outside the reader grammar. In particular a timeout before such
a head is conclusive. On conclusive inputs, separating identity from
Ω is necessary and sufficient for reflecting halting on all closed
inputs, and is equivalent to Pass. This is a result about raw public
evaluation. It makes no claim that arbitrary source programs pass
the type checker. The typed identity witnesses are described separately.

[Fast](Fast.v) computes the same verdict on ordered tables, including
all admitted batches from empty. The example beyond in
[Interface](Interface.v) has a checked assumption call around a
typed eta expansion. The old mixed grammar has no dictionary.
The new test returns Hold with the eta name intact. Querying the
eta name alone returns undecided. In unseen, even a missing argument
name is hidden by the assumption while the public call check fails.

## Compressed costs and native hooks

[CostTable](CostTable.v) stores a binary expansion count and the
remaining names for each row, oldest first during construction.
Exposing the argument permits composition with the next summary.
Stopping instead appends the **untouched** suffix to the residual.
The plan is exact on chronological inputs. Mere acyclicity is
insufficient for this implementation. In wrong_order the rule for
a refers to a still-unprocessed identity b. The direct expansion
takes two steps, but the table stops after one with b remaining.

[Storage](Storage.v) bounds the significant bits in the answer's
binary cost plus its residual length by the total forwarding-body
occurrences plus the query length. A one-row identity followed by a
missing name and any tail attains the bound. With N rows and M body
occurrences the stored summaries use at most N(M+1) such units.
A staircase with k+1 rows and 2k occurrences has at least
(k+1)(k+2)/2 units. These are logical lengths, with no assumptions
about heap sharing, name size or running time.

[Bare](Bare.v) and [Alarm](Alarm.v) treat arbitrary payloads at
recognized stops, including bare constants. A native hook on
Lean.reduceNat or Lean.reduceBool can intervene only when its
argument is bare. A further pending call shields the payload.
The first interruption index can be summarized in binary alongside
each cost. Alarm.public gives the exact public result at any fuel
for held and missing endpoints on an admitted table. Empty and
outside endpoints are outside that response theorem.

* [BareCases](BareCases.v) admits a five-row batch and checks four
  closed calls. At fuel three, c alone on the bare constant declines
  with UnsupportedExpression. With b inserted after c, the same
  prefix expands and the checker accepts the residual under the
  assumption. Both calls pass checking at fuel six.
* CostTable.Test uses 65 doubling rows and one assumption. Its
  query expands 2^65−1 times before stopping with names 65 and 64.
  The separate Alarm.Control example puts a native interruption at
  that same index. The public budget expires much earlier. These
  proofs use computed summaries and a correspondence theorem.
  They never materialize that many trace cells.

## Independent finite tests

Run `node indexed/link/compare.mjs` from the lean4lean directory.
The JavaScript model compared direct expansion with a separately
implemented summary on 315,900 queries over 2,025 tables, including
76,160 comparisons with an indexed recurrence and 3,094,376
fuel and round boundary checks. It found 25,441 native interruptions,
23,565 before the syntactic endpoint. In 192,752 cases a possible
individual interruption was hidden or never reached. A separate
6,750-table adversarial family had 3,375 duplicate-name cases and
9,732 timeouts among 20,250 singleton runs at 16 rounds. A finite
timeout by itself does not demonstrate a loop. The 130-row BigInt
example checks a formula at 2^129−1 in this model only.

See [the replay guide](../REPLAY.md) for the paired kernel checks,
transcript review and dependency pins. The overall project remains
at full_port_complete=false and proof_acceptance=false.
