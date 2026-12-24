# The cost of comparing public sorts

Take levels u, v readable under a common list ps of universe parameter
names. Let a, b be their positional LeanPort readings, U = length ps,
and let Q be the answer from comparing b against public reference a
using the [identification test](IDENTIFY.md). Q is a Boolean.

**The public checker and the numerical test agree at precisely
characterized fuel thresholds.** No normal form or slope table is a
premise to the checker equations. Let C(u) be the normalization cost
below and m = max(C(u), C(v)). For public sort operations use an
arbitrary environment and local context. The checked row assumes
that `check_level` passes on both arguments.

| Operation | If syntax agrees | Otherwise | Decisive answer |
|---|---:|---:|---|
| `level_equiv` | m | m | Accept Q |
| `defeq` on the two sorts | 1 | 1 + m | Accept Q |
| `check_defeq` on the two sorts | 1 | 2 + m | Accept unit if Q, reject with type mismatch otherwise |

Every lower fuel declines with `OutOfFuel`. Results persist above
threshold. [LevelSort](LevelSort.v) follows both comparison paths.
Syntactic equality terminates the quick comparison immediately.
Checked equality first checks the types of the two sorts. These
are sorts one successor higher. Their normalization costs rise by
one, with the same numerical equality answer. If they disagree,
the checker rejects at the type comparison.

For example, imax(succ(succ(0)),0) and zero both normalize at fuel
one. They have different syntax. Raw sort comparison accepts at two
and checked equality accepts at three. A sort compared with itself
takes one at both interfaces.

## Exact normalization fuel

[LevelNormalize](LevelNormalize.v) assigns each meta-free level t
two quantities, C(t) and R(t,x). The second is the cost of
normalizing imax(l,t) when C(l) = x. This is a structural calculation
even in the two cases where the implementation constructs fresh imax
expressions during recursion.

| t | C(t) | R(t,x) |
|---|---|---|
| zero | 1 | 1 |
| parameter | 1 | 1 + x |
| succ(a) | 1 + C(a) | 1 + max(x,C(a)) |
| max(a,b) | 1 + max(C(a),C(b)) | 1 + max(R(a,x),R(b,x)) |
| imax(a,b) | R(b,C(a)) | 1 + max(R(b,x),R(b,C(a))) |

For any expression, successful normalization at f is equivalent
to absence of metavariables and C(t) ≤ f. The exact successful list
of guarded atoms is stable. These are fuel units in the recursive
interface, with the same remaining budget passed to both children.
The theorem makes no running-time or space claim.

## From names to answers and back

[LevelReflect](LevelReflect.v) evaluates the positional reading at
the list obtained by mapping a name assignment over ps. Evaluation
reproduces the named result. Conversely, every list induces the
executable assignment used in the existing semantic-model theorem.
The comparison equations even allow repeated parameter names.
[LevelThreshold](LevelThreshold.v) transfers both executable
equivalence and dominance. For dominance the numerical test compares
max(a,b) to b. This equation concerns two given levels and makes no
one-hidden-operand cost claim for dominance.

[LevelProbe](LevelProbe.v) goes in the reverse direction for distinct
names. Every scoped positional level can be written as an executable
level, read back exactly, and accepted by `check_level`. For these
rendered sorts, the minimax cost of predicting eventual checked
agreement against a public reference is exactly
**2^U + U · 2^(U−1)** numerical calls to the hidden operand. The
experimenter is given only numerical evaluations of that operand.
This bound does not apply to the syntax-aware implementation's time
complexity. Nor does a numerical oracle alone expose syntactic fuel
costs. Padding a level with nested maxima against itself preserves
every value while increasing C.

## Provenance and controls

The guarded comparison completeness theorem is existing upstream
work. [UniverseCompleteness.v](UniverseCompleteness.v) comes from
[LeanPort at the pinned commit](https://github.com/FawadHa1der/lean4lean-to-rocq-hol/blob/5aaf5789ca978a823f2bca76d8882281b61cdf79/rocq/UniverseCompleteness.v)
and is replayed under `Joint`. The original import emitted Rocq's
deprecated `From Coq` warning, which the existing archive validator
rejects. We changed that import to `From Stdlib` and prepended a
provenance comment. No proof body changed. See [license](../LeanPort-LICENSE),
[notice](../LeanPort-NOTICE) and [replay](REPLAY.md).

The independent [JavaScript calculation](identify.mjs) generated 640
pairs at arities zero to four and checked 112,768 valuations. It found
110 syntactically identical pairs, 243 more numerically equal pairs
and 287 different pairs. It independently expands the normalizer's
recursive calls and emits direct tests at one below, exactly at and
four above each predicted threshold. The first eight pairs at each
arity produced 360 finite goals under one common four-name parameter
list. All reduced by `vm_compute` and
reflexivity against the actual interfaces. These scratch tests are
outside the recursive archive counts.

From `verification/cloud/lean4lean` with Rocq on PATH and a checked
arity tree, use a fresh scratch directory.

```sh
node indexed/identify.mjs --check
node indexed/identify.mjs --emit > "$SCRATCH/SortProbe.v"
sha256sum "$SCRATCH/SortProbe.v"
rocq compile -q -Q "$ARITY/LeanPort" LeanPort "$SCRATCH/SortProbe.v"
```

The emitted source with Node 24.22.3 had SHA-256
`1f9948952490e57001651d16b92bb298bfde892b2573fa9ed6d9a642636d48d0`.
