(** Preservation under extension is stronger than agreement of all
    tests in isolation. Include both program universality and the
    assignment of one constructor to the opposite indexed fibre. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum StratClosed Numerical LabelledProgram
  ArrowReader LimitDecl MultiDecl MultiPair MultiContext MultiExample
  MultiSpectrum MultiSort MultiProgram MultiIndex.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record observations (rs ss:list entry) : Prop := {
  obs_selectors : agree rs ss;
  obs_sorts : same_sorts rs ss;
  obs_numerical : numerical (world rs) <-> numerical (world ss);
  obs_labelled : labelled_programs (world rs) <-> labelled_programs (world ss);
  obs_readable : readable_programs (world rs) <-> readable_programs (world ss);
  obs_crossed : forall W G H u, VCtxWF (world rs) W G -> VCtxWF (world ss) W H ->
    vlevel_wf W u ->
    (VHasType (world rs) W G (L u) (rTy u) <-> VHasType (world ss) W H (L u) (rTy u))
}.

Lemma suffice rs ss : valid rs -> valid ss -> agree rs ss -> observations rs ss.
Proof.
  intros r s eq. pose proof (proj1 (agree_numbers r s) eq) as nums.
  assert (start : begins rs <-> begins ss) by
    (rewrite <- (one_exact r), <- (one_exact s); apply nums).
  constructor.
  - exact eq.
  - apply (proj2 (same_sorts_exact r s)). intro k. apply nums.
  - rewrite (numerical_exact (VEnvDeclsWF_to_VEnvWF (trace r))),
      (numerical_exact (VEnvDeclsWF_to_VEnvWF (trace s))).
    split; intros h k; apply nums; apply h.
  - now rewrite (labelled_exact r), (labelled_exact s).
  - now rewrite (readable_exact r), (readable_exact s).
  - intros W G H u g h w. rewrite (crossed_constructor r g w),
      (crossed_constructor s h w), start. reflexivity.
Qed.

Theorem two_preserve rs : valid rs -> exists ss, incl ss rs /\ length ss <= 2 /\
  valid ss /\ forall ts, valid (ts ++ rs) -> valid (ts ++ ss) ->
    observations (ts ++ ss) (ts ++ rs).
Proof.
  intro r. destruct (robust_pair r) as (ss & inc & len & s & same).
  exists ss. split; [exact inc|]. split; [exact len|]. split; [exact s|].
  intros ts a b. exact (suffice b a (same ts b a)).
Qed.

Theorem context_matters :
  observations [booster] [shelf] /\ ~ contextual [booster] [shelf] /\
  numerical (world both) /\ ~ numerical (world capped).
Proof.
  destruct cases as [_ [b [f [x y]]]].
  pose proof (proj1 (proj2 numerical_boost)) as full.
  pose proof (proj2 (proj2 finite_boost)) as bounded.
  split.
  - apply (suffice b f), (proj2 (agree_numbers b f)). intro k.
    rewrite (proj1 (proj2 alone) k), (proj2 (proj2 alone) k). reflexivity.
  - split; [|exact (conj full bounded)].
    intro h. apply bounded.
    exact (proj1 (obs_numerical (suffice x y (h [starter] x y))) full).
Qed.

Print Assumptions suffice.
Print Assumptions two_preserve.
Print Assumptions context_matters.
