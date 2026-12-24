(** The repeated argument check has only two different inputs.
    First compare the domain with the local identity type. Subsequent
    calls compare the domain with the declared codomain. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition price a c b d :=
  let first:=S (bill a (arr b b)) in
  if same a (arr b b) then
    match d with
    | 0 => first
    | S _ => Nat.max first (S (bill a c))
    end
  else first.

Definition valid a c b d :=
  same a (arr b b) && match d with 0=>true | S _=>same a c end.

Lemma minimum a c b d : 2<=price a c b d.
Proof.
  pose proof (BottomSelfBill.positive a (arr b b)).
  unfold price. destruct (same a (arr b b)),d;lia.
Qed.

Section Lookup.
Variables (env:environment) (n:name) (s:style) (a c b:Arrows.tree) (v:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a c)) v).

Lemma next G d f :
  infer (S (S f)) env [] (ctx G) (nest n b (S d)) =
  (ty <- infer (S (S f)) env [] (ctx G) (nest n b d) ;;
   ok <- defeq_method (checker (S f) env []) (ctx G) (paint a) ty ;;
   ignored <- require ok TypeMismatch ;; Accept (paint c)).
Proof.
  rewrite !CrossBase.infer_step_eq.
  change (nest n b (S d)) with (EApp (ReferenceInfer.ref n) (nest n b d)).
  cbn [infer_step]. rewrite (@ReferenceInfer.lookup env n s _ _ (S f) _ true hit).
  cbn [Syntax.bind paint]. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
  unfold application_type_defeq,instantiate. rewrite ReferenceWhnfTyped.ordinary,BottomView.subst.
  destruct (infer_step _ _ _ _ _ _ _) as [ty| |];try reflexivity.
  cbn [Syntax.bind]. destruct (defeq_method _ _ _ _) as [[|]| |];reflexivity.
Qed.

Theorem inference G d f :
  infer f env [] (ctx G) (nest n b (S d)) =
    if price a c b d<=?f then
      if valid a c b d then Accept (paint c) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  destruct f as [|[|f]].
  - rewrite (proj2 (Nat.leb_gt (price a c b d) 0) ltac:(pose proof (minimum a c b d);lia)).
    reflexivity.
  - rewrite (proj2 (Nat.leb_gt (price a c b d) 1) (minimum a c b d)).
    rewrite CrossBase.infer_step_eq.
    change (nest n b (S d)) with (EApp (ReferenceInfer.ref n) (nest n b d)).
    cbn [infer_step]. now rewrite (@ReferenceInfer.lookup env n s _ _ 0 _ true hit).
  - assert (cmp : forall x, defeq_method (checker (S f) env []) (ctx G) (paint a) (paint x) =
        if bill a x<=?S f then Accept (same a x) else Decline OutOfFuel)
      by (intro;apply compare).
    induction d as [|d ih].
    + rewrite next. change (nest n b 0) with (body (ident b)).
      rewrite BottomRepair.ident_type. cbn [Syntax.bind Nat.leb]. rewrite cmp.
      unfold price,valid. destruct (same a (arr b b));
        change (S (bill a (arr b b))<=?S (S f)) with (bill a (arr b b)<=?S f);
        destruct (bill a (arr b b)<=?S f);reflexivity.
    + rewrite next,ih. unfold price,valid.
      destruct (same a (arr b b));[|destruct (S (bill a (arr b b))<=?S (S f));reflexivity].
      destruct d;rewrite !BottomDecision.budget;cbn [andb].
      all: destruct (S (bill a (arr b b))<=?S (S f));[|reflexivity].
      all: change (S (bill a c)<=?S (S f)) with (bill a c<=?S f);
        destruct (bill a c<=?S f) eqn:cost,(same a c) eqn:eq;
        cbn [andb Syntax.bind];try reflexivity;now rewrite cmp,cost,?eq.
Qed.
End Lookup.

Print Assumptions minimum.
Print Assumptions next.
Print Assumptions inference.
