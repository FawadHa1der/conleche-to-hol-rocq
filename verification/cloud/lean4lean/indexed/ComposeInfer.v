(** The checker never looks inside an earlier body during inference.
    In a one-variable context the entire word costs at most one
    domain comparison, irrespective of its length. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SeedInstall SpineInfer.

From Joint Require Import ComposeTable AtomCost.
From Joint Require BottomCost BottomCheck BottomCompare BottomInfer BottomEntry BottomAdmit
  BottomSelfBill CrossBase ReferenceInfer HorizonAdmit AfterRun.

Definition level a w := match w:word with
  | []=>0 | _::_=>BottomCompare.bill a a end.
Definition sample_of a (gs:graph) w :=
  if forallb (fun i=>i<?length gs) w
  then (level a w,returns a) else (0,fails UnknownConstant).
Lemma inside n w : forallb (fun i=>i<?n) w=true <-> below n w.
Proof.
  unfold below. rewrite forallb_forall,Forall_forall.
  split;intros good i mem;apply Nat.ltb_lt;exact (good i mem).
Qed.
Lemma cost a w :
  SpineInfer.cost (edges a w) [a] (var 0)=(level a w,returns a).
Proof.
  induction w as [|j w ih];[reflexivity|].
  change (BottomCost.supplied a a (SpineInfer.cost (edges a w) [a] (var 0))=
    (BottomCompare.bill a a,returns a)).
  rewrite ih. unfold BottomCost.supplied. cbn [fst snd].
  rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
  pose proof (BottomSelfBill.positive a a). f_equal. destruct w;cbn [level];lia.
Qed.

Lemma missing a gs w x n g : ~below (length gs) w ->
  BottomInfer.step (table a gs) (S n) g (calls w x)=Reject UnknownConstant.
Proof.
  induction w as [|j u ih];intro bad;[exfalso;apply bad;constructor|].
  change ((ty <- BottomInfer.step (table a gs) (S n) g (ReferenceInfer.ref (index j)) ;;
     BottomInfer.use (table a gs) (S n) g ty (calls u x))=Reject UnknownConstant).
  unfold BottomInfer.step at 1. destruct (lt_dec j (length gs)) as [ok|later].
  - destruct (@ComposeTable.lookup a gs j ok) as [w hit].
    rewrite (@ReferenceInfer.lookup _ _ exposed _ _ (S n) g true hit).
    cbn [Syntax.bind]. unfold BottomInfer.use. cbn [D paint].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. rewrite ih;[reflexivity|].
    intro rest. apply bad. now constructor.
  - unfold ReferenceInfer.ref. cbn [infer_step]. unfold get_constant.
    rewrite fresh by lia. reflexivity.
Qed.

Lemma inner a gs w n :
  BottomInfer.step (table a gs) (S n) (ctx [a]) (calls w (EBVar 0))=
    BottomCost.answer (S n) (sample_of a gs w).
Proof.
  unfold sample_of. destruct (forallb _ w) eqn:test.
  - apply inside in test. change (EBVar 0) with (body (var 0)).
    rewrite (spine a),(@SpineInfer.step _ _ [a] (var 0) (S n) (@ComposeTable.found a gs w test)),cost. reflexivity.
  - rewrite missing;[reflexivity|]. now rewrite <-inside,test.
Qed.

Print Assumptions inside.
Print Assumptions cost.
Print Assumptions missing.
Print Assumptions inner.
