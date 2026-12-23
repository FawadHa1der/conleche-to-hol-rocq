# After the first bounded case

Read [the result](README.md) and check the latest branch tip before
choosing work. Retain the older [full-port instructions](../../RESUME.md)
and [research recovery notes](../dependent/CONTINUE.md). The previous
open question about a motive constantly one has a proof in this folder.
The [two-way comparison and one-step preservation test](../comparison/README.md)
are now proved. Work on GitHub Pages is independent.

## Immediate research questions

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
2. **Reduction.** The single redex with one free universe parameter
   detects failure of subject reduction in every noncollapsed positive
   case. At rank one try strengthening the failure to every closed sort
   argument, using `RankUnique` along the conversion path returned by
   `peel_cast`. Seek an operational fragment larger than the program
   image which is still closed under raw beta reduction.
3. **Admission.** Compare the actual inductive admission premises to
   the two-branch counterexample. A theorem about `VEnvDeclsWF` gives
   no acceptance result about an executable checker. For the broader
   port, the archived 195-root union still needs a complete audit.
4. **Computation.** The internal diagonal theorem leaves a different
   question open. Formalize an external many-one reduction from an
   established undecidable problem to weak-head termination restricted
   to well-typed terms, with checked encodings and both directions.
   Keep the raw evaluator separate from conversion and typing.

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
* Keep new files outside the historical `dependent` tree since the
  offline reviewer checks coverage of every proof file there. Keep
  frozen inputs and evidence byte-for-byte. Version further manifests,
  drivers and evidence folders separately. Ask the kernel about each
  new theorem, check the recursive closure and record all categories.
* Keep `proof_acceptance=false` and `full_port_complete=false` until
  all required project correspondences and audits pass.
