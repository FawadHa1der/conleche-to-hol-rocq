(** A monomorphic ordinary declaration can rebuild an application.
    The separate native hook still runs, even on a closed head. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Lookup.
Variable env : environment.
Variable n : name.
Variable s : style.
Variables (ty v:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] ty v).

Lemma get ps : get_constant env ps n []=Accept (entry s n [] ty v).
Proof. unfold get_constant. rewrite hit. destruct s;reflexivity. Qed.

(** Even a manually assembled table using a Nat constructor name
    cannot satisfy the constructor preconditions at the same time. *)
Lemma disabled : n=core_zero_name \/ n=core_succ_name -> core_nat_ready env=false.
Proof.
  unfold core_nat_ready. destruct (find_decl core_nat_name env) as [d|];[|reflexivity].
  destruct (decl_kind_of d);try reflexivity.
  unfold core_ctor_shape. intros [eq|eq];rewrite <-eq,hit;
    destruct s;now rewrite !andb_false_r.
Qed.

Lemma zero : name_eqb n core_zero_name && core_nat_ready env=false.
Proof.
  destruct (name_eqb n core_zero_name) eqn:e;[|reflexivity].
  apply name_eqb_eq in e. now rewrite disabled by auto.
Qed.

Lemma native rec f g x :
  core_reduce_nat rec f env g (EApp (EConst n []) x)=Accept None.
Proof.
  unfold core_reduce_nat. cbn [core_spine].
  destruct (name_eqb n core_succ_name) eqn:e.
  - apply name_eqb_eq in e. now rewrite disabled by auto.
  - rewrite hit. destruct s;reflexivity.
Qed.

Lemma bare rec f ps g :
  whnf_round_step rec f env ps g (EConst n [])=
    Accept (if ReferenceWhnf.opens s then WhnfContinue v else WhnfDone (EConst n [])).
Proof.
  unfold whnf_round_step. cbn [whnf_core_step]. rewrite get.
  cbn [Syntax.bind]. rewrite zero.
  unfold finish_whnf_unfold,core_unfold. cbn [core_spine]. rewrite get.
  destruct s;reflexivity.
Qed.

Lemma rebuilt mode f ps cheap g x :
  whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps cheap g
    (EApp (EConst n []) x)=Accept (EApp (EConst n []) x).
Proof.
  assert (head : whnf_core_method (checker_mode mode (S f) env ps) cheap g (EConst n [])=
    Accept (EConst n [])).
  { change ((_ <- get_constant env ps n [] ;; Accept (EConst n []))=Accept (EConst n [])).
    now rewrite get. }
  cbn [whnf_core_step core_spine]. rewrite head. cbn [Syntax.bind core_apps fold_left].
  unfold core_reduce_quotient,core_reduce_recursor. cbn [core_spine]. rewrite hit.
  destruct s;reflexivity.
Qed.

Lemma call mode f ps g x :
  core_reduce_native (EApp (EConst n []) x)=Accept None ->
  whnf_round_step (checker_mode mode (S f) env ps) (S f) env ps g
    (EApp (EConst n []) x)=
    Accept (if ReferenceWhnf.opens s then WhnfContinue (EApp v x)
      else WhnfDone (EApp (EConst n []) x)).
Proof.
  intro no_hook. unfold whnf_round_step. rewrite rebuilt. cbn [Syntax.bind]. rewrite no_hook.
  cbn [Syntax.bind]. rewrite native. cbn [Syntax.bind].
  unfold finish_whnf_unfold,core_unfold. cbn [core_spine]. rewrite get.
  destruct s;reflexivity.
Qed.

Lemma blocked mode f ps g x :
  core_reduce_native (EApp (EConst n []) x)=Decline UnsupportedExpression ->
  whnf_round_step (checker_mode mode (S f) env ps) (S f) env ps g
    (EApp (EConst n []) x)=Decline UnsupportedExpression.
Proof.
  intro blocked. unfold whnf_round_step. rewrite rebuilt. cbn [Syntax.bind].
  now rewrite blocked.
Qed.
End Lookup.

Print Assumptions disabled.
Print Assumptions native.
Print Assumptions rebuilt.
Print Assumptions call.
Print Assumptions blocked.
