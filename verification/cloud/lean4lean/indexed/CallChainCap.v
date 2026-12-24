(** Acceptance by proof irrelevance is independent of the round limit.
    A sealed head returns the application intact. An unfolding head
    past the limit yields no result at any public fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require ReferenceWhnfProgram CallChain.

Section Lookup.
Variables (env:environment) (n:name) (s:style) (b:Arrows.tree).
Hypothesis hit : ReferenceInfer.present env n s (arr b b).
Local Abbreviation x := (nest n b).
Local Abbreviation y := (body (ident b)).

Theorem reduction ps g d f :
  whnf f env ps g (x (S d)) =
    if ReferenceWhnf.opens s then
      if (S (need (S d))<=?f) && (S (S d)<=?normal_whnf_rounds)
      then Accept y else Decline OutOfFuel
    else if 2<=?f then Accept (x (S d)) else Decline OutOfFuel.
Proof.
  destruct (ReferenceWhnf.opens s) eqn:active.
  - exact (@ReferenceWhnfChain.public env n s (arr b b) b ps g hit active f (S d)).
  - exact (@ReferenceWhnfProgram.hidden env n s (arr b b) ps g f _ hit active
      (support env n b d) (hook n b d)).
Qed.

Lemma local_whnf ps g f :
  whnf f env ps g y = if 1<=?f then Accept y else Decline OutOfFuel.
Proof.
  destruct f;[reflexivity|]. unfold whnf. now rewrite BottomSelf.support.
Qed.

Theorem common ps g d :
  (exists f k z, whnf f env ps g (x (S d))=Accept z /\ whnf k env ps g y=Accept z) <->
  ReferenceWhnf.opens s=true /\ S d<normal_whnf_rounds.
Proof.
  split.
  - intros (f & k & z & lhs & rhs). rewrite local_whnf in rhs.
    destruct (1<=?k);[injection rhs as <-|discriminate].
    rewrite reduction in lhs. destruct (ReferenceWhnf.opens s) eqn:active.
    + split;[reflexivity|].
      destruct (_ && _) eqn:go;[|discriminate].
      apply andb_true_iff in go as [_ bound]. now apply Nat.leb_le in bound.
    + destruct (2<=?f);discriminate.
  - intros [active below]. exists (S (need (S d))),1,y.
    rewrite reduction,active,Nat.leb_refl,(proj2 (Nat.leb_le _ _) below),local_whnf.
    split;reflexivity.
Qed.

Theorem boundary G d :
  let f:=repair b in
  check_defeq f env [] (ctx G) (x (S d)) y=Accept tt /\
  check_defeq f env [] (ctx G) y (x (S d))=Accept tt /\
  whnf f env [] (ctx G) y=Accept y /\
  if ReferenceWhnf.opens s then
    if S (S d)<=?normal_whnf_rounds then whnf f env [] (ctx G) (x (S d))=Accept y
    else forall k, whnf k env [] (ctx G) (x (S d))=Decline OutOfFuel
  else whnf f env [] (ctx G) (x (S d))=Accept (x (S d)) /\ x (S d)<>y.
Proof.
  cbv zeta. destruct (@CallChain.checked env n s b (body (ident (arr b b))) G d (repair b) hit)
    as [l r]. rewrite Nat.leb_refl in l,r.
  split;[exact l|]. split;[exact r|].
  assert (enough:3<=repair b) by (unfold repair;lia).
  split;[now rewrite local_whnf,(proj2 (Nat.leb_le 1 (repair b)) ltac:(lia))|].
  destruct (ReferenceWhnf.opens s) eqn:active.
  - destruct (Nat.leb_spec (S (S d)) normal_whnf_rounds) as [lt|ge].
    + rewrite reduction,active,(proj2 (Nat.leb_le _ _) lt).
      now rewrite (proj2 (Nat.leb_le (S (need (S d))) (repair b)) ltac:(unfold need;lia)).
    + exact (@ReferenceWhnfChain.blocked env n s (arr b b) b [] (ctx G) hit active (S d)
        (proj1 (Nat.lt_succ_r _ _) ge)).
  - rewrite reduction,active,(proj2 (Nat.leb_le 2 (repair b)) ltac:(lia)). split;[reflexivity|discriminate].
Qed.
End Lookup.

Print Assumptions reduction.
Print Assumptions local_whnf.
Print Assumptions common.
Print Assumptions boundary.
