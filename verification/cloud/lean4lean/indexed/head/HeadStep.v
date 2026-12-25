(** Direct LeanPort calculation for one inspected name. The declaration
    type, binder information, binder annotation and hint are arbitrary.
    The only argument restriction concerns the separate native hook. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition row i ty h v :=
  Build_declaration i [] ty v (match v with Some _=>DDefinition | None=>DAssumption end) h.
Definition call n t := EApp (EConst n []) t.
Definition safe t := forall n, core_reduce_native (call n t)=Accept None.
Definition start (p:bool) x :=
  if p then EApp (ELam NameAnon BDefault (EBVar 0) (EBVar 0)) x else x.
Definition enter (p:bool) (f:nat) := if p then 2<=?f else 1<=?f.

Lemma absent env n : read env n=Some Absent -> find_decl n env=None.
Proof.
  unfold read. destruct (find_decl n env) as [[i ps ty v k h]|];[|reflexivity].
  destruct ps,v;try discriminate;[destruct e,k|destruct k];try discriminate.
  match goal with |- context [parse ?x]=>destruct (parse x);discriminate end.
Qed.
Lemma held env n : read env n=Some Terminal ->
  exists i ty h,find_decl n env=Some (row i ty h None).
Proof.
  unfold read. destruct (find_decl n env) as [[i ps ty v k h]|];[|discriminate].
  destruct ps,v;try discriminate;[destruct e,k|destruct k];try discriminate.
  - match goal with |- context [parse ?x]=>destruct (parse x);discriminate end.
  - intros. now exists i,ty,h.
Qed.
Lemma link env n w : read env n=Some (Forward w) ->
  exists i ty h j b a,find_decl n env=
    Some (row i ty h (Some (ELam j b a (wrap w (EBVar 0))))).
Proof.
  unfold read. destruct (find_decl n env) as [[i ps ty v k h]|];[|discriminate].
  destruct ps,v;try discriminate;[destruct e,k|destruct k];try discriminate.
  match goal with |- context [parse ?x]=>destruct (parse x) eqn:get end;[|discriminate]. intro yes. injection yes as <-.
  apply decode in get. rewrite get. repeat eexists.
Qed.
Lemma safe_tail u x : safe x -> safe (wrap u x).
Proof. destruct u;[trivial|intros _ j;reflexivity]. Qed.
Lemma join u w x : wrap (u++w) x=wrap u (wrap w x).
Proof. induction u;[reflexivity|]. cbn [List.app wrap]. now rewrite IHu. Qed.
Lemma beta u j b a t : core_beta (ELam j b a (wrap u (EBVar 0))) [t]=wrap u t.
Proof.
  assert (subst:instantiate_many (wrap u (EBVar 0)) [t]=wrap u t).
  { induction u;[reflexivity|]. exact (f_equal (call a0) IHu). }
  change (core_beta_collect (wrap u (EBVar 0)) [] [t]=wrap u t).
  destruct (wrap u (EBVar 0));exact subst.
Qed.

Section Step.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Definition step f := whnf_round_step (checker_mode mode f env ps) f env ps g.
Lemma after f j b a u t :
  step f (EApp (ELam j b a (wrap u (EBVar 0))) t)=step f (start true (wrap u t)).
Proof.
  unfold step,whnf_round_step.
  assert (eq:whnf_core_step (checker_mode mode f env ps) f env ps false g
    (EApp (ELam j b a (wrap u (EBVar 0))) t)=
    whnf_core_step (checker_mode mode f env ps) f env ps false g (start true (wrap u t))).
  { destruct f as [|k];[reflexivity|].
    change (whnf_core_method (checker_mode mode (S k) env ps) false g
        (core_beta (ELam j b a (wrap u (EBVar 0))) [t])=
      whnf_core_method (checker_mode mode (S k) env ps) false g (wrap u t)).
    now rewrite beta. }
  now rewrite eq.
Qed.
Lemma miss n t f p : find_decl n env=None ->
  step f (start p (call n t))=if enter p f then Reject UnknownConstant else Decline OutOfFuel.
Proof.
  intro hit. assert (no:get_constant env ps n []=Reject UnknownConstant).
  { unfold get_constant. now rewrite hit. }
  assert (bad:forall k,whnf_core_step (checker_mode mode (S k) env ps) (S k) env ps
    false g (call n t)=Reject UnknownConstant).
  { intro k. assert (head:whnf_core_method (checker_mode mode (S k) env ps) false g (EConst n [])=
      Reject UnknownConstant).
    { change ((_ <- get_constant env ps n [] ;; Accept (EConst n []))=Reject UnknownConstant).
      now rewrite no. }
    unfold call. cbn [whnf_core_step core_spine]. now rewrite head. }
  destruct f as [|[|f]],p;try reflexivity;unfold step,whnf_round_step.
  - now rewrite bad.
  - change (whnf_core_step _ _ _ _ _ _ (start _ _)) with
      (whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g (call n t)).
    now rewrite bad.
  - now rewrite bad.
Qed.
Section Row.
Variables (n i:name) (ty:expr) (h:reducibility_hints) (v:option expr).
Hypothesis hit:find_decl n env=Some (row i ty h v).
Lemma get : get_constant env ps n []=Accept (row i ty h v).
Proof. unfold get_constant. rewrite hit. destruct v;reflexivity. Qed.
Lemma native rec f t :
  core_reduce_nat rec f env g (call n t)=Accept None.
Proof.
  unfold call,core_reduce_nat. cbn [core_spine].
  destruct (name_eqb n core_succ_name) eqn:e.
  - apply name_eqb_eq in e.
    assert (disabled:core_nat_ready env=false).
    { unfold core_nat_ready. destruct (find_decl core_nat_name env) as [d|];[|reflexivity].
      destruct (decl_kind_of d);try reflexivity.
      unfold core_ctor_shape. rewrite <-e,hit. destruct v;now rewrite !andb_false_r. }
    now rewrite disabled.
  - rewrite hit. destruct v;reflexivity.
Qed.
Lemma rebuilt f t :
  whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g (call n t)=Accept (call n t).
Proof.
  assert (head:whnf_core_method (checker_mode mode (S f) env ps) false g (EConst n [])=
    Accept (EConst n [])).
  { change ((_ <- get_constant env ps n [] ;; Accept (EConst n []))=Accept (EConst n [])).
    now rewrite get. }
  unfold call. cbn [whnf_core_step core_spine]. rewrite head. cbn [Syntax.bind core_apps fold_left].
  unfold core_reduce_quotient,core_reduce_recursor. cbn [core_spine]. rewrite hit.
  destruct v;reflexivity.
Qed.
Lemma one f t : safe t ->
  step (S f) (call n t)=Accept
    (match v with None=>WhnfDone (call n t) | Some y=>WhnfContinue (EApp y t) end).
Proof.
  intro guard. unfold step,whnf_round_step. rewrite rebuilt. cbn [Syntax.bind].
  rewrite guard. cbn [Syntax.bind]. rewrite native. cbn [Syntax.bind].
  unfold finish_whnf_unfold,core_unfold,call. cbn [core_spine]. rewrite get. destruct v;reflexivity.
Qed.
Lemma first f p t : safe t ->
  step f (start p (call n t))=if enter p f then Accept
    (match v with None=>WhnfDone (call n t) | Some y=>WhnfContinue (EApp y t) end)
    else Decline OutOfFuel.
Proof.
  intro guard. destruct f as [|k];[destruct p;reflexivity|].
  pose proof (one k guard) as base. destruct p;[|exact base]. destruct k as [|k];[reflexivity|].
  unfold step,whnf_round_step in *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _)) with
    (whnf_core_step (checker_mode mode (S k) env ps) (S k) env ps false g (call n t)).
  rewrite rebuilt. rewrite rebuilt in base. exact base.
Qed.
End Row.
End Step.

Print Assumptions absent.
Print Assumptions held.
Print Assumptions link.
Print Assumptions safe_tail.
Print Assumptions join.
Print Assumptions beta.
Print Assumptions after.
Print Assumptions miss.
Print Assumptions get.
Print Assumptions native.
Print Assumptions rebuilt.
Print Assumptions one.
Print Assumptions first.
