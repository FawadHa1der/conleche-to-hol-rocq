(** A neutral needs no shared type hypothesis. Recover a common function
    by walking up the spine from its variable. At each application,
    product cancellation supplies the common type of the next arguments.
    Additional binders introduced to observe a neutral can be skipped. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import RecoverTyping Subject SubjectRename StratChain
  StratUnique StratEndpoints StratReduction StrengthReduction StrengthClosed
  EmptyKernel SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation cl := (VEnvWF_closed VEnvWF_empty).

From Joint Require Import Readback.

Lemma read_variable {U H i} :
  RebuildSpine U H (VBVar i) (VBVar i).
Proof.
  intros r G x y w wg wh l h [T tx] _.
  assert (same : x = y).
  { apply (proj1 (vlift'_inj r x y)). now rewrite <- l, <- h. }
  subst y. now exists T.
Qed.

Lemma read_application {U H f g a b} :
  RebuildSpine U H f g -> Rebuild U H a b ->
  RebuildSpine U H (VApp f a) (VApp g b).
Proof.
  intros ih jh r G x y w wg wh l h tx ty.
  destruct x as [| | |p c| |], y as [| | |q d| |];
    cbn [vlift'] in l,h; try discriminate.
  injection l as -> ->. injection h as -> ->.
  destruct (VExprWF_app_inv VEnvWF_empty wg tx) as [A [B [hp hc]]].
  destruct (VExprWF_app_inv VEnvWF_empty wg ty) as [C [D [hq hd]]].
  pose proof (@ih _ _ _ _ w wg wh eq_refl eq_refl
    (ex_intro _ _ hp) (ex_intro _ _ hq)) as fs.
  pose proof (empty_align wg hp fs) as fg.
  destruct (proj1 (empty_sorted_pi wg (empty_unique wg hq (VIsDefEq_refl_r fg))))
    as [u dom].
  pose proof (@jh _ _ _ _ _ w wg wh eq_refl eq_refl hc
    (VDF_defeqDF dom hd)) as args.
  eexists. exact (VDF_appDF fg args).
Qed.

Lemma read_context {U H p q D} :
  VCtxWF E U (D ++ H) ->
  RebuildSpine U (D ++ H) (vliftN (length D) 0 p) (vliftN (length D) 0 q) ->
  Rebuild U H p q.
Proof.
  intros wd ih r G x y T w wg wh -> -> tx ty.
  pose proof (@VCtxLiftN_zero (length D) D H eq_refl) as ins.
  pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) ins) as wp.
  pose proof (VCtxLift'_comp w wp) as both.
  apply (empty_align wg tx).
  refine (@ih _ _ _ _ both wg wd _ _ (ex_intro _ _ tx) (ex_intro _ _ ty));
    rewrite vlift'_comp, vlift'_consN_skipN; reflexivity.
Qed.

Lemma read_sort {U H u v} : vlevel_equiv u v ->
  Rebuild U H (VSort u) (VSort v).
Proof.
  intros same r G x y T w wg wh l h tx ty.
  destruct x, y; cbn [vlift'] in l,h; try discriminate.
  injection l as ->. injection h as ->.
  exact (empty_align wg tx (ex_intro _ _ (@VDF_sortDF E U G _ _ (VIsDefEq_sort_inv_l tx)
    (VIsDefEq_sort_inv_l ty) same))).
Qed.

Print Assumptions read_application.
Print Assumptions read_context.
Print Assumptions read_sort.
