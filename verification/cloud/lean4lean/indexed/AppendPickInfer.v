(** Inference and checking against a selected prefix in a mixed environment. *)
From Stdlib Require Import List Arith Bool Lia NArith.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias SeedTower ComposeData.
From Joint Require SpineInfer.
From Joint Require Import PickTable AtomCost ComposeInfer ComposeAdmit.
From Joint Require BottomCost BottomCheck BottomCompare BottomInfer
  BottomSelfBill CrossBase ReferenceInfer.

From Joint Require Import AppendPickCore.
From Joint Require PickInfer PickRead.

Section Prefix.
Variables (ns:list name) (a:Arrows.tree) (gs:graph) (env:environment).
Hypothesis state:ready ns a env gs.

Lemma missing w x n g : below (length ns) w -> ~below (length gs) w ->
  BottomInfer.step env (S n) g (calls ns w x)=Reject UnknownConstant.
Proof.
  intro bound. induction bound as [|j u lt _ ih];intro bad;[exfalso;apply bad;constructor|].
  change ((ty <- BottomInfer.step env (S n) g (ReferenceInfer.ref (at_name ns j)) ;;
     BottomInfer.use env (S n) g ty (calls ns u x))=Reject UnknownConstant).
  unfold BottomInfer.step at 1. destruct (lt_dec j (length gs)) as [ok|later].
  - destruct (@PickRead.lookup ns a env gs j (proj1 state) ok) as [w hit].
    rewrite (@ReferenceInfer.lookup _ _ exposed _ _ (S n) g true hit).
    cbn [Syntax.bind]. unfold BottomInfer.use. cbn [D paint].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. rewrite ih;[reflexivity|].
    intro rest. apply bad. now constructor.
  - unfold ReferenceInfer.ref. cbn [infer_step]. unfold get_constant.
    rewrite ((proj2 state) j ltac:(lia) lt). reflexivity.
Qed.

Lemma inner w n : below (length ns) w ->
  BottomInfer.step env (S n) (ctx [a]) (calls ns w (EBVar 0))=
    BottomCost.answer (S n) (sample_of a gs w).
Proof.
  intro bound. unfold sample_of. destruct (forallb _ w) eqn:test.
  - apply inside in test. change (EBVar 0) with (body (var 0)).
    rewrite (spine ns a),(@SpineInfer.step _ _ [a] (var 0) (S n)
      (@AppendPickCore.found ns a env gs w (proj1 state) test)),PickInfer.cost. reflexivity.
  - rewrite missing;[reflexivity|assumption|]. now rewrite <-inside,test.
Qed.

Lemma inference w n : below (length ns) w ->
  infer (S (S n)) env [] empty_context (value ns a w)=
  if test (length gs) w then
    if Nat.max 1 (level a w)<=?S n then Accept (paint (D a)) else Decline OutOfFuel
  else Reject UnknownConstant.
Proof.
  intro bound.
  pose proof (@BottomInfer.binding env (S n) empty_context a _
    (sample_of a gs w) (@inner w n bound)) as run.
  change (infer (S (S n)) env [] empty_context (value ns a w)=
    BottomCost.answer (S n) (bind_cost a (sample_of a gs w))) in run.
  rewrite run. unfold BottomCost.answer,sample_of,test.
  destruct (forallb _ w);reflexivity.
Qed.

Theorem checking w f : below (length ns) w ->
  check f env [] empty_context (value ns a w) (paint (D a))=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept tt else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  intro bound.
  unfold check. rewrite BottomCheck.sort.
  destruct f as [|[|n]];try reflexivity. cbn [Syntax.bind Nat.leb].
  rewrite (@inference w n bound). destruct (test _ _);[|reflexivity].
  unfold price. destruct (Nat.leb_spec (Nat.max 1 (level a w)) (S n)).
  - cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (BottomCompare.agrees _ _) eq_refl).
    destruct (Nat.leb_spec (BottomCompare.bill (D a) (D a)) (S (S n))),
      (Nat.leb_spec (Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a))) (S (S n)));
      try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a))) (S (S n)));[lia|reflexivity].
Qed.

End Prefix.

Print Assumptions missing.
Print Assumptions inner.
Print Assumptions inference.
Print Assumptions checking.
