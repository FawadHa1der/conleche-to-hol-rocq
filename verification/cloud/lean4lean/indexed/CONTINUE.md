# Continue from the shared-universe family

**Latest continuation** — [RESEARCH.md](RESEARCH.md) follows the
[independent-universe decision procedure](INDEPENDENT.md) and
[executable correspondence](EXECUTION.md). The earlier handoff follows.

**Update** — [NEXT.md](NEXT.md) supersedes this checkpoint. The
[composition problem](COMPOSITION.md), [open branches, prefix and
program reduction](MACHINE.md) below have since been addressed within
the scopes described there. The original plan follows.

Use `research/dependent-observers` in
`FawadHa1der/conleche-to-hol-rocq`. Check local history and working
files, fetch, compare and preserve later commits before editing. Keep
the existing proof files, manifests and raw logs intact. The
[full port](../../CONTINUE.md) has separate recovery instructions.
Keep `full_port_complete=false` and `proof_acceptance=false`.

## Starting point

Read the [summary](README.md), [exact criterion](LIMIT.md) and
[replay procedure](REPLAY.md). Run the paired reviewer with the
pinned LeanPort checkout and the JavaScript checks. Existing trees
at `/tmp/arity-v1`, `/tmp/arity-reproduction-v1` and under
`/workspace/scratch` can disappear. Check their digests, never assume
they survived. Use only reviewed trees for evidence. In particular,
ad hoc copies of individual objects in scratch are for development.

The machine here had 17.58 GiB host RAM, a 16 GiB cgroup limit,
no swap, five visible CPUs with a four-core quota and about 7 GiB
free disk before the new runs. Check again. One build in each of
two separate directories fit at the same time. No full-port build
or change to GitHub Pages is needed for these experiments.

## Most informative next experiment

Check **composition**. A single one-parameter dependent block has a
decidable cutoff. Two such transfers can produce a larger spectrum
than either individual spectrum. The smallest pair observed by
[orbit.mjs](orbit.mjs) was

    v₁(u) = 1                     v₂(u) = imax (u+1) u

Alone the first stops at 1 and the second stays at 0. Together the
first supplies a positive input on which the second always advances.
This is a prediction about a combined LeanPort history. The finite
experiment and single-block theorem do not prove it for that history.

1. Retain one family B and the same two nullary constructors.
   Give the second recursor a fresh name. Generalize
   [LimitDependent.partial](LimitDependent.v) and
   [LimitRaised.transfer](LimitRaised.v) to arbitrary names and a
   well-formed host with the signatures and both equations. First
   prove the concrete two-recursor `VDInduct` passes the declarative
   history judgment, or record the precise obstruction.
2. Prove the least closed set contains 1 and closes under successor
   at positive inputs. For the reverse bound, select the appropriate
   graph [recursor](FibreRec.v) by name and check both rule pairs.
   [FibreSound.tracks](FibreSound.v) holds for each recursor in the
   same eventual model. For a finite cut b it should suffice that
   both transfers return at most b there.
3. For a finite list of transfers use pointwise max in the numerical
   argument. The maximum is attained by one actual rule. Do not
   assume a new equality of recursor terms. Test especially a
   zero-preserving motive with a positive eventual offset.
4. Check executable rejection separately. A history alone makes no
   statement about admissibility of extra recursors.

## Further boundaries

* Determine injectivity for the specific dependent block v(u) = u.
  It has the same spectrum as v = 0. The proof in
  [prop_safe](LimitDependent.v) requires the motive to be identically
  zero. A zero-only spectrum does not provide that hypothesis.
  Test product cancellation at a symbolic level with a motive
  depending on the selector index. Avoid using S(1) as a complete
  test, in view of [Contrasts](Contrasts.v).
* Extend [FibreGate.accepted](FibreGate.v) beyond the empty prefix,
  and reconstruct the **open** executable reductions for both arms.
  [IotaBridge.admitted_open](IotaBridge.v) already does this for the
  three singleton inputs. Include a wrong-index check. On the Direct
  singleton, even raw equality with the correct branch was insufficient
  to certify typing in [IndexMismatch](IndexMismatch.v).
* Compare the constant-free theories of the dependent successor
  recursor, the shorter observer and Promote. The transfer proofs
  establish the same selector tests. The existing erasure is only
  from the shorter observer into Promote. Its constant motive cannot
  supply arbitrary dependent fibres of a recursor.
* For the larger correspondence, connect the labelled open program
  simulation to the expression reader and a checked reduction
  fragment. The universal programming witnesses here use unsound
  declarative environments, so successful executable admission of
  those witnesses cannot be presumed.

## Failed shortcuts to keep as controls

One iterate missed 315 positive fixed points in the bounded syntax
run. A growing expression alone can fix zero. A positive start and
growth alone can lead to a finite plateau. Testing all numerical
levels cannot replace a symbolic check. At arbitrary graph inputs
the chosen branch can have the wrong type, which is why
[FibrePick](FibrePick.v) closes token evidence upwards **inside**
the target fibre. The proof of both equations uses the actual
constructor indices, where the selected branch is well typed.
