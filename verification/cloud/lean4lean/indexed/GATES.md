# Every index can vary, even in the discarded branches

Fix the certified seven-action history `BodyChecks.ds`. For every
positive integer N, [GatesCount.fixed](GatesCount.v) constructs a
list of **2^N distinct executable terms** with these properties.

* All decline with `OutOfFuel` below three units of public `whnf`
  fuel. All return the very same identity function from three onward.
* All read successfully and actively reduce to the same weak-head
  normal form in LeanPort.
* Exactly one term in the list has any declarative type.

The proof uses an N-node tree. The first guard chooses left after a
single Church selection. Its right subtree contains all the remaining
guards. At each node an independent program selects an index. Flipping
any one of the N answers breaks typing. The other answers cannot
compensate for it. The constant bound three concerns public evaluation.
It says nothing about term size, reading time or type checking time.

## Arbitrary layouts

[GatesMask](GatesMask.v) numbers the internal nodes of an arbitrary
finite binary tree in preorder. At a node, b specifies which constructor
the major returns and j specifies its delay. The independent index
program has delay k and chooses b XOR the bit at this position. Both
programs use the typed selectors of [SyncSample](SyncSample.v).
The leaf bit chooses one of [two different lambda terms](SYNC.md)
of the same type. All bits and delays may differ between nodes.

The public result follows the major choices. Its least fuel is one at
a leaf and `2 + max(1+j, selected cost)` at a node. This is independent
of every k and every mismatch bit. The `distinct` theorem proves exact
syntactic equality of executable terms in a fixed layout precisely
when their bits agree throughout the numbered interval.
[GatesMaskTyping.unique](GatesMaskTyping.v) characterizes typability
by equality to the all-zero program. [GatesCount](GatesCount.v)
enumerates representatives, proves coverage and absence of duplicate
syntax, and proves the 2^N count. The count is for these specific
programs with fixed layout and delays. Many other readings of the
same public result may be typable.

## What holds for arbitrary index expressions?

[Gates](Gates.v) allows any readable executable expression in the
index position of **each** dynamic node. The guard is a labelled
lambda program with two constructor slots. The static terminal menus
are those of [DecisionTree](DECISION.md). Assume a readable leaf
assignment, local assumption slots, scoped programs and readable
indices. Erasing the indices replaces each by the old fixed left
index. The new semantics separates two invariants.

1. **Fuel.** [GatesTrace.threshold](GatesTrace.v) proves that for
   each fuel the original and erased executions decline for insufficient
   fuel together. Both are either successful or out of fuel. In
   particular they halt together. This holds for untyped trees too.
   The trace keeps both the public syntax and the repaired syntax.
   If a reached guard normalizes to a lambda or applied constructor,
   the public result is that node with its **original** major. The
   repair replaces the major by its normal form and keeps the index.
2. **Value.** [GatesExact.unchanged](GatesExact.v) starts with a
   tree whose reading has **any** declarative type in a well-formed
   term context. Replace the indices throughout by arbitrary readable
   expressions, even divergent or ill-typed ones. If the erasures
   agree, the entire public response agrees at every fuel. Only the
   starting tree needs a type.

[GatesActive](GatesActive.v) reflects active termination through every
forced major and projects the trace to a path followed by a possible
repair. For each candidate active normal form, `active_value` gives an
equivalence with a trace whose repaired expression reads as that
candidate. This direction also covers untyped programs.
[GatesExact.exact](GatesExact.v) strengthens the equivalence to the
**actual public result** for any initially typable reading. Preservation
along guard reductions and rigidity of the family `B` at every index
rule out both kinds of miss. No termination assumption is made for
programs in that argument.

[GatesTyping](GatesTyping.v) gives a separate recursive typing test.
Every index has the selector type, every major inhabits the fibre
over its written index, and every leaf has the common goal type.
The conjunction is necessary and sufficient for that goal, and
suffices to characterize existence of any type when the root is
dynamic. Both subtrees count. In an empty term context, when raw
head-beta paths reach the expected projections and constructors,
`compare` reduces a node's index and major obligation to individual
typability plus equality of the two answers.

## Independent checks and limits

The closure evaluator in [gates.mjs](gates.mjs) uses lambda syntax
for the ballots and inert atoms for the tags and leaf results. A
separate traversal computes the required fuel from each visited
node's depth and guard delay. On Node 24.22.3, `node gates.mjs --check`
tested all ordered binary shapes through five internal nodes, all
major choices and all mismatch masks with a fixed rule for delays
and leaves. It covered 1,619 layouts, 46,949 programs and 464,773
fuel settings. A comparison restricted to reached nodes produced
11,764 false positives against the whole-tree agreement condition.
Substituting a looping term for every index preserved each tested
threshold. A nested untyped miss yielded distinct public syntax
when only its index changed, even though both thresholds were five.

These are finite model checks. The JavaScript comparison checks
ballot agreement and omits LeanPort's dependent typing rules. The
Rocq statements concern the concrete evaluator and the declarative
semantics of this history. They leave open the behavior of public
inference and admission for arbitrary nested gates. One next test
is a single bad index at increasing depth in the skipped subtree of
`GatesCount.hidden`. Its public cost stays at three. Measure when
the checker can actually expose the mismatch. See the
[replay guide](REPLAY.md).
