# When to stop looking through lets

There is a least depth after which the [head-let transformation](../zeta/Sweep.v)
stops changing a given table. There is no uniform depth even for
two declarations admitted at fuel seven. Reaching the least depth
also leaves some genuine semantic questions unanswered.

## Computing the depth without contracting the lets

[Grade](Grade.v) traverses the original body under the outer lambda.
Keep a list of costs, nearest binding first. Initially the list
is empty. The cost of a variable is its entry, defaulting to zero.

* For a let, compute the initializer's cost and push it on the
  list when visiting the body. Return one plus the body's cost.
* For metadata, add one only when its contents have positive cost.
  Trailing metadata alone changes nothing.
* Every other head has cost zero. This traversal stops at an
  application, including an application of a literal lambda.

For instance, give v a chain of twelve aliases. The depth of
`let y := v in y` is 13, while `let y := v in x` needs only one
if x names the surrounding lambda parameter. A metadata layer
around the occurrence of y raises 13 to 14. Checking whether two
successive sweeps agree can stop too early. At a metadata layer
hiding a let, depths zero and one agree, then two changes the body.

[Grade.substitute](Grade.v) proves that inserting a cost at a
de Bruijn index agrees with actual substitution. Grade.settled
characterizes absence of a remaining head let beneath metadata.
Grade.least gives the same test for equality with **every** later
sweep. Grade.linear bounds the required depth by the number of
lets and metadata nodes visited in the original syntax tree. This
bounds depth, with no claim about the size of substituted terms.

[Complete.least](Complete.v) takes the maximum over eligible
declarations. It is the least bound for the entire table. A
particular query can finish sooner. On histories satisfying
`chunks`, Complete.parsed characterizes success at depth k by
success at the computed depth and k at least this large. For
ordered environments Complete.any_probe and Complete.unknown
respectively capture all answers obtainable at some depth and
inconclusiveness at every depth.

[Sites](Sites.v) removes the depth argument from the public WHNF
planner and the joint price decision. Its stability theorem allows
the bound to change after a later admitted batch. The original
site must pass check. The equality of WHNF on local program
replacements additionally requires a conclusive original answer.
The four-target width and row minima from [Trade](../zeta/Trade.v)
still hold at the computed bound.

## Two different obstructions

1. [Hierarchy](../zeta/Hierarchy.v) inserts metadata around two
   let bodies. [Alias](../zeta/Alias.v) uses only nested lets
   instead. At every k the two batches still pass public checks
   at seven. Their depth-k answers agree for every word. The
   distinguished singleton gets no answer until k+1, where one
   passes through and the other pauses at a lambda. They have
   opposite reflection behavior under every erasure-preserving
   labelling. [Sites.tight](Sites.v) computes the exact budget
   k+1 and attains the syntactic bound on both pure let stacks.
2. [Complete.counterexample](Complete.v) puts one beta redex
   in place of the let, using the following two functions.

       fun x => (fun y => y) x
       fun x => (fun y => fun z => y (y z)) x

   Now even the entire family of bounded probes agrees on **every
   word at every depth**. Both tables have budget zero. Both
   public batches and the same closed identity check pass at
   seven, and check_defeq accepts the functions at twelve.
   At the singleton the first method on a local program runs
   the core with fuel f−2. The second returns the instantiated
   lambda at f≥3. The equations cover both modes. Only the first
   reflects halting of all scoped raw inputs. The second succeeds
   even on Ω. Executable equality here concerns the two checked
   functions. Raw replacements need no typing evidence.

[The guarded beta calculation](../beta/README.md) addresses the
local operational issue. A general reader for the enlarged
fragment is still open. Rerun the 20,000 finite depth checks with
`node ../zeta/lets.mjs` from this directory. See [REPLAY](../REPLAY.md)
for the separate kernel evidence. Both `full_port_complete=false`
and `proof_acceptance=false` remain in force.
