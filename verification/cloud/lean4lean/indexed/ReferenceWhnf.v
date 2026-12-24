(** Public WHNF of a named identity. A theorem and a definition
    (even with HintOpaque) unfold here. Axiom and opaque entries
    preserve the head. No freshness or reserved-name premise is needed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition opens s :=
  match s with definition _ | theorem => true | assumption | opaque => false end.

Definition stored s n a :=
  entry s n [] (paint (arr a a)) (body (ident a)).

Section Lookup.
Variable env : environment.
Variable n : name.
Variable s : style.
Variable a : Arrows.tree.
Hypothesis hit : find_decl n env=Some (stored s n a).

Lemma get ps : get_constant env ps n []=Accept (stored s n a).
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
    Accept (if opens s then WhnfContinue (body (ident a)) else WhnfDone (EConst n [])).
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
    Accept (if opens s then WhnfContinue (EApp (body (ident a)) x)
      else WhnfDone (EApp (EConst n []) x)).
Proof.
  intro no_hook. unfold whnf_round_step. rewrite rebuilt. cbn [Syntax.bind]. rewrite no_hook.
  cbn [Syntax.bind]. rewrite native. cbn [Syntax.bind].
  unfold finish_whnf_unfold,core_unfold. cbn [core_spine]. rewrite get.
  destruct s;reflexivity.
Qed.
End Lookup.

Lemma two mode :
  exists m, whnf_round_limit mode=S (S m).
Proof. exists (Nat.pred (Nat.pred (whnf_round_limit mode))). destruct mode;reflexivity. Qed.

Lemma rounds step m s x y z :
  step x=Accept (if opens s then WhnfContinue y else WhnfDone x) ->
  step y=Accept (WhnfDone z) ->
  run_whnf_rounds (S (S m)) step x=Accept (if opens s then z else x).
Proof.
  intros first last. cbn [run_whnf_rounds]. rewrite first. destruct (opens s);[|reflexivity].
  cbn [Syntax.bind]. now rewrite last.
Qed.

Theorem constant_mode env n s a ps g mode f :
  find_decl n env=Some (stored s n a) ->
  whnf_method (checker_mode mode f env ps) g (EConst n []) =
  if 1 <=? f then Accept (if opens s then body (ident a) else EConst n [])
    else Decline OutOfFuel.
Proof.
  intro hit. destruct f as [|f];[reflexivity|].
  change (run_whnf_rounds (whnf_round_limit mode)
    (whnf_round_step (checker_mode mode f env ps) f env ps g) (EConst n [])=
    Accept (if opens s then body (ident a) else EConst n [])).
  destruct (two mode) as [m eq]. rewrite eq. eapply rounds;[apply bare,hit|reflexivity].
Qed.

Theorem applied_mode env n s a b ps g mode f :
  find_decl n env=Some (stored s n a) ->
  whnf_method (checker_mode mode f env ps) g (EApp (EConst n []) (body (ident b))) =
  if 2 <=? f then
    Accept (if opens s then body (ident b) else EApp (EConst n []) (body (ident b)))
  else Decline OutOfFuel.
Proof.
  intro hit. destruct f as [|[|f]];[reflexivity|destruct mode;reflexivity|].
  change (run_whnf_rounds (whnf_round_limit mode)
    (whnf_round_step (checker_mode mode (S f) env ps) (S f) env ps g)
      (EApp (EConst n []) (body (ident b)))=
    Accept (if opens s then body (ident b) else EApp (EConst n []) (body (ident b)))).
  destruct (two mode) as [m eq]. rewrite eq.
  eapply rounds;[exact (@call env n s a hit mode f ps g (body (ident b)) eq_refl)|reflexivity].
Qed.

Theorem constant env n s a ps g f :
  find_decl n env=Some (entry s n [] (paint (arr a a)) (body (ident a))) ->
  whnf f env ps g (EConst n [])=
  if 1 <=? f then Accept (if opens s then body (ident a) else EConst n [])
    else Decline OutOfFuel.
Proof.
  intro hit. rewrite <-(@constant_mode env n s a ps g NormalReduction f hit).
  destruct f;reflexivity.
Qed.

Theorem applied env n s a b ps g f :
  find_decl n env=Some (entry s n [] (paint (arr a a)) (body (ident a))) ->
  whnf f env ps g (EApp (EConst n []) (body (ident b)))=
  if 2 <=? f then
    Accept (if opens s then body (ident b) else EApp (EConst n []) (body (ident b)))
  else Decline OutOfFuel.
Proof.
  intro hit. rewrite <-(@applied_mode env n s a b ps g NormalReduction f hit).
  destruct f;[reflexivity|]. unfold whnf. cbn [core_supported]. now rewrite BottomSelf.support.
Qed.

Print Assumptions get.
Print Assumptions disabled.
Print Assumptions zero.
Print Assumptions native.
Print Assumptions bare.
Print Assumptions rebuilt.
Print Assumptions call.
Print Assumptions rounds.
Print Assumptions constant_mode.
Print Assumptions applied_mode.
Print Assumptions constant.
Print Assumptions applied.
