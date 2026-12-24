(** The body K_b = fun _ : b => I_b is a valid closed program.
    The invalid call K_b I_b still returns I_b, even when repeated.
    Derive the exact WHNF behaviour with any declaration style. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition constant b := Arrows.lam b (ident b).
Definition header b := arr b (arr b b).
Definition stored s n b := entry s n [] (paint (header b)) (body (constant b)).

Section Lookup.
Variables (env:environment) (n:name) (s:style) (b:Arrows.tree).
Hypothesis hit : find_decl n env=Some (stored s n b).

Lemma get ps : get_constant env ps n []=Accept (stored s n b).
Proof. unfold get_constant. rewrite hit. destruct s;reflexivity. Qed.

Lemma native rec f g x :
  core_reduce_nat rec f env g (EApp (EConst n []) x)=Accept None.
Proof.
  unfold core_reduce_nat. cbn [core_spine].
  destruct (name_eqb n core_succ_name) eqn:e.
  - apply name_eqb_eq in e.
    assert (disabled : core_nat_ready env=false).
    { unfold core_nat_ready. destruct (find_decl core_nat_name env) as [d|];[|reflexivity].
      destruct (decl_kind_of d);try reflexivity.
      unfold core_ctor_shape. rewrite <-e,hit. destruct s;now rewrite !andb_false_r. }
    now rewrite disabled.
  - rewrite hit. destruct s;reflexivity.
Qed.

Lemma start f ps g d :
  whnf_round_step (checker (S f) env ps) (S f) env ps g (nest n b (S d)) =
  Accept (if ReferenceWhnf.opens s
    then WhnfContinue (EApp (body (constant b)) (nest n b d))
    else WhnfDone (nest n b (S d))).
Proof.
  assert (head : whnf_core_method (checker (S f) env ps) false g (EConst n [])=
    Accept (EConst n [])).
  { change ((_ <- get_constant env ps n [] ;; Accept (EConst n []))=Accept (EConst n [])).
    now rewrite get. }
  assert (app : whnf_core_step (checker (S f) env ps) (S f) env ps false g
    (nest n b (S d))=Accept (nest n b (S d))).
  { change (nest n b (S d)) with (EApp (EConst n []) (nest n b d)).
    cbn [whnf_core_step core_spine]. rewrite head. cbn [Syntax.bind core_apps fold_left].
    unfold core_reduce_quotient,core_reduce_recursor. cbn [core_spine]. rewrite hit.
    destruct s;reflexivity. }
  unfold whnf_round_step. rewrite app. cbn [Syntax.bind].
  change (nest n b (S d)) with (EApp (EConst n []) (nest n b d)).
  rewrite hook. cbn [Syntax.bind]. rewrite native. cbn [Syntax.bind].
  unfold finish_whnf_unfold,core_unfold. cbn [core_spine]. rewrite get.
  destruct s;reflexivity.
Qed.

Lemma finish f ps g x :
  whnf_round_step (checker (S f) env ps) (S f) env ps g
    (EApp (body (constant b)) x)=Accept (WhnfDone (body (ident b))).
Proof.
  change (Accept (WhnfDone (instantiate_many (body (ident b)) [x])) =
    Accept (WhnfDone (body (ident b)))).
  rewrite instantiate_many_single,form. unfold instantiate. cbn [Syntax.subst].
  now rewrite BottomView.subst.
Qed.

Theorem reduction ps g d f :
  whnf f env ps g (nest n b (S d)) =
    if 2<=?f then Accept (if ReferenceWhnf.opens s then body (ident b) else nest n b (S d))
    else Decline OutOfFuel.
Proof.
  destruct f as [|[|f]];[reflexivity| |];unfold whnf;rewrite support;[reflexivity|].
  change (run_whnf_rounds (whnf_round_limit NormalReduction)
    (whnf_round_step (checker (S f) env ps) (S f) env ps g) (nest n b (S d)) =
    Accept (if ReferenceWhnf.opens s then body (ident b) else nest n b (S d))).
  destruct (ReferenceWhnf.two NormalReduction) as [m eq]. rewrite eq.
  eapply ReferenceWhnf.rounds;[apply start|apply finish].
Qed.
End Lookup.

Print Assumptions native.
Print Assumptions start.
Print Assumptions finish.
Print Assumptions reduction.
