# After the first bounded case

Read [the result](README.md) and check the latest branch tip before
choosing work. Retain the older [full-port instructions](../../RESUME.md)
and [research recovery notes](../dependent/CONTINUE.md). The previous
open question about a motive constantly one has a proof in this folder.
The [two-way comparison and one-step preservation test](../comparison/README.md)
are now proved. See also the [halting and safety reduction](../safety/README.md)
and [small-term classification](../safety/SMALL.md). Work on GitHub Pages
is independent.

## Current status

[The later results](../next/README.md) resolve the higher bounded ranks,
show that all numerical equations can coexist with symbolic separation
outside the two-constructor family, and prove the direct-head singleton
criterion. Use [the new handoff](../next/CONTINUE.md) and the
[extended replay guide](../next/REPLAY.md) first. The older problem
statements below explain the starting point.

## Earlier research questions

1. **Higher bounded ranks.** For the two-constructor block with motive
   constantly n ≥ 2, prove or refute S(n+1). S(n) already follows from
   erased instances. An upper bound at n+1 plus downward closure would
   give the exact numerical spectrum. A weaker first goal is to refute
   total collapse via one excluded sort typing. The rank-one proof
   cannot be copied verbatim. S(2) forces Prop ≡ (Π _ : Prop, Prop)
   at Sort 1 and breaks the original head test. The theorem
   `LowRank.thin_cutoff` bounds this particular model.
   By `Conservative.same_spectrum` and `Conservative.same_collapse`
   it suffices to work in `minimal 0 (VLSucc (VLSucc VLZero))` for
   n = 2. This theory has no constants and just one extra equation.
2. **Reduction.** [Stuck.v](../safety/Stuck.v) now rules out every
   sort-headed application at rank one. [Strategy.v](../safety/Strategy.v)
   classifies failures on a family of typed programs by weak-head
   halting. Seek a decidable sufficient condition for safety larger
   than the bottom-annotated image. Try a typed grammar with inert
   arguments and restricted uses of variables. Recheck substitution,
   preservation under binders and pattern matching.
3. **Admission.** [The ordinary gate and concrete fixture](../admission/README.md)
   now separate the two-constructor histories. `generated_safe` covers
   any submitted recursor list with fixed inputs B, L, R. Generalize to
   arbitrary fresh names and constructor orders, or treat a singleton
   proposition with a non-proof field. Prove when the field being an
   index changes large elimination. Keep the actual executable test
   separate from the projection and the full set of environment invariants.
   The broader 195-root union still needs a complete audit.
4. **Computation.** [DiagonalSafety.v](../safety/DiagonalSafety.v)
   gives a many-one reduction from the Scott diagonal problem K and
   rules out even a lambda recognizer of preservation on source indices.
   The classifier receives the Scott code of the index p. A stronger
   goal would feed it literal target syntax. Formalize a translation
   from Scott-encoded data to a fixed target encoding, proving that a
   putative decider on target syntax induces one on the indices. Be
   precise about weak-head observations on encoded data. Alternatively
   connect the source language to a standard machine model.

## A possible higher-rank model, currently speculative

Try assigning a common distinguished point to every carrier. For a
fixed cutoff n, interpret universes below n by a singleton. At n put
two distinct codes, both decoding to the singleton. The element
representing Sort n should decode to that two-element universe and be
available one level higher. At higher stages try tagged dependent
products and lower universe tags. Collapse a product to the distinguished
point when all fibres are singletons. Interpret the constant point
section by that same point even in other products. This aims to make
lambda interpretation independent of which codomain derivation was
used. Examine the large-domain small-fibre case of imax carefully.

This is a proposal only. Outstanding obligations include well-founded
decoding, universe size and closure, explicit interpretation of application
and abstraction, substitution, conversion, beta and eta, and soundness of
every rule. Do not silently assume a hierarchy of inaccessible cardinals
or report a conditional set-theoretic argument as an unconditional proof.
A smaller syntactic model would avoid those size assumptions.

## Local replay and recovery

Start with the [combined guide](../REPLAY.md) for the latest full list
of modules and checks, including the executable extension. Current
research build directories included `/tmp/census-v1` and
`/tmp/admission-v1`. They are caches, never substitutes for the archived
records or a fresh build. The toolchain can be extracted again using
`bounded/prepare-rocq.sh` and the six packages in `/tmp/sid` if present.

* Verify actual resources and current Git state. This checkout initially
  had 16 GiB cgroup RAM, a four-CPU quota and about 8.6 GiB disk free
  after the new prover setup. Recheck before starting any large job.
* The pinned LeanPort source checkout was at `/workspace/leanport`.
  The research shell used `source /tmp/sid/env` for Rocq 9.3.1. The
  older standalone checks used `source /tmp/env` in a separate shell.
  These caches are transient. Verify versions and the checkout revision.
  If absent, obtain the official Rocq and Stdlib versions listed in
  [README](README.md). [Package hashes](packages.sha256) record the
  Debian amd64 inputs of the local extraction. The locally extracted
  loader was used only for the research prover and worker processes.
* A scratch build may still exist at `/tmp/bridge`. It contains trial
  files. Never treat it as audit evidence. In a scratch build use
  `rocq compile -q -Q LeanPort LeanPort -Q Joint Joint Joint/New.v`.
  Start from a new replay if dependencies are absent or have changed.
* For a new incremental project module in `safety`, see the command
  in [SMALL.md](../safety/SMALL.md#replay). A completed baseline was
  available at `/tmp/preserve-v1`. The driver verifies the base sources,
  objects and logs before copying them to a new build. Include all
  relevant modules in dependency order. Keep existing drivers frozen.
* Keep new files outside the historical `dependent` tree since the
  offline reviewer checks coverage of every proof file there. Keep
  frozen inputs and evidence byte-for-byte. Version further manifests,
  drivers and evidence folders separately. Ask the kernel about each
  new theorem, check the recursive closure and record all categories.
* Keep `proof_acceptance=false` and `full_port_complete=false` until
  all required project correspondences and audits pass.
