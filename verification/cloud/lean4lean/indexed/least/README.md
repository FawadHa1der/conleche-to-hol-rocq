# Universal computation at a permanently inconclusive site

Suppose LeanPort accepts a single exposed definition of the form
`z : A → U := fun x : A => t` from empty. A and U are arbitrary
finite arrow trees. Every leaf has the common bottom interpretation
B = ∀ P : Prop, P. The body t is a tree-labelled lambda program
with x as its only possible free variable.

We can decide two different questions about this site.

* Does evaluating z on every closed raw program have the same
  weak-head halting behavior as evaluating that program directly?
* Can a closed internal Scott test select branches correctly when
  **both the test and the branches** are observed through z?

Compute the weak head normal form of t with x left free. The three
possibilities give all the answers.

| Open result | Static probe at saturation | Reflects halting | Closed Scott tests satisfying the contract |
|---|---|---|---|
| x | Pass | Yes | None |
| A lambda | Pause | No | All |
| x applied to m ≥ 1 operands | Unknown forever | No | None |

In the last case there is still a universal computation. For **every**
closed program p, insert m unused lambdas around p and send the
result to z. The call succeeds at some fuel exactly when p halts at
weak head. The operands can themselves contain x. In particular,
failure of direct reflection does not imply existence of a Scott test.

The formal statements are [Resolve.reflection, diagonal, universal
and unknown](Resolve.v). They hold for any labelling that erases back
to its input. The quantifier on the rightmost column uses the weak
branch-observation contract [Diagonal.answers](../peel/Diagonal.v).
In the lambda case every branch succeeds, making the contract
vacuous. No conclusion about arbitrary external algorithms is needed.
Only the declaration is assumed admitted in this experiment. Raw
substitution of an arbitrary program need not pass the query checker.

## A two-test distinction

Take A = (B → B) → (B → B) and let t be x applied to the identity
on B. The identity succeeds at this site and Ω fails. Those two
tests alone suggest the wrong answer. The closed term λy.Ω halts
immediately, yet the site applies it to an operand and loops.

[Resolve.two_tests](Resolve.v) and [Spine](Spine.v) give an exact
replacement. Direct reflection holds iff Ω fails and **λy.Ω
succeeds**. These are mathematical tests of eventual behavior.
The decision procedure uses the computed open normal form, avoiding
any search for evidence of divergence.

The general proof transports weak-head reductions through substitution.
For an applied variable, [Trap.consumes](Trap.v) proves that m unused
lambdas discard all m operands. For the diagonal, write C[p] for
the open normal form with p substituted for x. Given a proposed
classifier d, take a and b to be Ω and identity, each padded by m
lambdas. Build the closed challenge

    r = λq. λ^m. (λx. C[x]) (d q a b)

Here q refers past the m unused binders. Observing r applied to its
own supplied Scott code first discards the outer operands and then
rebuilds the entire observation around the test. Consequently the
test succeeds exactly when the challenge succeeds. Correct branch
selection would make it fail on success and succeed on failure.
This proof does not assume a running term can quote itself.

## Which types guarantee a conclusive probe?

[Domain](Domain.v) and [DomainCert](DomainCert.v) establish public
admission from empty, precise checking charges, and original certified
histories for this one-row family. [DomainRun](DomainRun.v) identifies
public evaluation with direct application at the same fuel, including
after later admissions retaining the row. The substituted body gets
one less unit of fuel. The open semantic argument above uses this
last equation.

Assign false to B and Boolean implication to every arrow.
[Inhabit](Inhabit.v) constructs either a closed inhabitant of any
tree or a closed map from it to B. It also decides existence of an
inhabitant of T under G by testing whether truth of every entry of G
implies truth of T. This completeness uses one class of leaves.

[Classify.spectrum](Classify.v) gives the exact domain criterion for
eventual conclusiveness on **every** such admitted definition.

* A leaf is safe for this probe.
* A domain D → R is safe iff D evaluates to false.

Indeed, in context x : D → R a well-typed argument of type D
exists iff D is true. If one exists, x applied to the constructed
argument is an admitted permanent unknown. Otherwise [NoArgumentAll](NoArgumentAll.v) excludes all applied-variable normal forms.
At a safe domain the computed stabilization depth is exactly the
first conclusive probe. In particular, this holds for B → B in the
original [two-row installation](Install.v). A domain's safety
concerns coverage of this probe. It is not a kernel security claim.

## Computing the least fuel without guessing a search bound

[Model.steps](Model.v) interprets the syntax structurally. A function
value records a weak-head step count and a function on interpreted
arguments. One beta expansion increments the current cost and the
cost of applying that function to further operands. Inert variables
cost zero. The fundamental lemma proves the computed number n is
the exact count of ordinary weak-head contractions on the erasure.
This part allows arbitrary Boolean leaf labels. On ill-typed terms
the interpreter uses arbitrary defaults, with no correctness claim.

[Open.arbitrary](Open.v) extends the earlier closed result. Even
on open programs full residual stabilization is equivalent to
weak-head halting. A rejected static batch would end at an applied
variable in the open computation. Its final charge is still known.
A terminating ordinary trace of length n bounds the number of guarded
batches. [Compute.receipt](Compute.v) proves that counting leading
metadata after that one bounded pass gives the **least** stationary
depth k. The source programs emit no such metadata. This procedure
needs neither unbounded search nor a normalization proof as input.

For compatible programs, `Compute.exact` returns the entire public
fuel curve in contexts with the indicated assumption slots, including
the actual result expression on success. Reading k as the depth of
guarded rewriting, the final charge is as follows.

| Terminal situation | Minimum public fuel |
|---|---:|
| Lambda or bare variable | k + 1 |
| Applied variable | k + 2 |
| Rejected batch ending at an applied variable | k + 3 |

For closed programs only the first case occurs. For open ones
[Telescope.public](Telescope.v) gives the exact attainable interval
at **every** k, over all programs that pass checking at some fuel.
A slot is eligible when it is an arrow whose domain has an inhabitant
in that same telescope. The upper endpoint is k+3 when slot zero is
eligible, k+2 when only other slots are eligible, k+1 otherwise.
The lists [B → B], [B, B → B] and [B → B, B] realize all three
endpoints. [OpenCost.gap](OpenCost.v) gives open pairs passing
`check_defeq` at three with arbitrarily different fuel thresholds.

## Original definitions and public queries

[InstallCert](InstallCert.v) proves the two-row forwarding experiment
has an original certified history iff its body has the required
compatible type under x : B → B. The codomain is arbitrary.
[InstallResult](InstallResult.v) covers arbitrary typed arguments
over a bottom telescope. Each successful result reads back at the
source type, definitionally equal to the original call and weak-head
normal for every pattern in every original certificate.

[Predict.transaction](Predict.v) computes separate checking and
evaluation thresholds and the result, even for a body that uses x.
For a closed body of depth k the two-row identity query first succeeds
at max(3,k+2). [RouteInstall](RouteInstall.v) also handles extensions.
For the earlier wrapped forwarding graphs, write h+1 for the number
of wrappers per row, d for the expanded forwarding count, and p for
the computed direct payload fuel. Both policies require d strictly
below their round limit. Then [Route](Route.v) and [Predict.policy](Predict.v) give the following exact method thresholds.

| d | 0 | 1 | ≥2 |
|---|---:|---:|---:|
| Fuel | p | h+2+p | h+2+max(2,p) |

## Checking at two, evaluating at exponential fuel

Let b = B → B. Start with identity on b. Iterate the fixed operator
λf : b → b. λx : b. f (f x) n times and apply the result to identity
on B. Install the closed body in the two-row experiment.

[DoubleCheck](DoubleCheck.v) and [DoubleRun.split_cost](DoubleRun.v)
give these simultaneous equalities for every n.

| Quantity | Exact value |
|---|---:|
| Variable, application and lambda nodes in the body | 5 + 8n |
| Minimum common installation and identity query checking fuel | 2 |
| Ordinary weak-head contractions | 3·2ⁿ − 2 |
| Guarded batch depth | 2ⁿ⁺¹ − 1 |
| Minimum direct WHNF fuel | 2ⁿ⁺¹ |
| Minimum installed query WHNF fuel | 2ⁿ⁺¹ + 1 |

For n = 6 the computed tuple of ordinary contractions, depth,
direct fuel and checking fuel is (190,127,128,2). This is a fuel
separation. It does not bound wall time or the size of each reduct.

## Independent experiment

Run `node indexed/least/check.mjs` from the lean4lean directory.
Backward proof search on all 197 tree shapes through six internal
nodes found 137 closed-inhabited types and 97 domains admitting
an application of the free variable. The guarded and unguarded batch
evaluators agreed on the predicted fuel and observation category
for 1,364 examples. A separate leftmost-redex traversal checked
the final syntax and ordinary contraction count. The script also checks thirteen
doubling heights and nine widths with repeated use of the variable.
The identity-and-loop false positive is retained. Exhaustion at
40 batches in this experiment has no force as a divergence proof.
The script omits the LeanPort declaration checker. See [REPLAY](../REPLAY.md) for the separate Rocq evidence.

## Next test for composition

The script ends with a counterexample to combining observations by
their three classes alone. Let I be identity on B and b = B → B.
With the usual de Bruijn shifts implicit, consider

    C[f] = f I                 (f : b → b)
    D[x] = λy : b. x           (x : b)

C alone applies its argument. D alone returns a lambda. Neither
reflects directly, yet the inlined C[D[x]] reduces to x. Replacing
D by the constant function returning I leaves its class unchanged
and removes the recovered x. The JavaScript tests concern local
inlining. Next prove the corresponding public two-declaration
equation, tracking the pending operand across delta steps. Check
support, both round limits and exact fuel before transferring the
Scott classification.
