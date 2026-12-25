(** The outermost rows come first, as in LeanPort's environment.
    The inner row gets to push its operands first on the final spine. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Front Require Import HeadStep.
From Least Require Domain.
From Weave Require Frame.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Record item:=make { key:name; dom:tree; cod:tree; args:list (tm tree) }.
Definition pending (ys:list item) := concat (map args (rev ys)).
Definition query ys (n:name) p:=fold_right (fun y x=>call (key y) x) (call n (body p)) ys.
Definition hit env n a b t:=find_decl n env=
  Some (entry exposed n [] (paint (arr a b)) (Domain.value a t)).
Definition installed env y:=hit env (key y) (dom y) (cod y) (Frame.frame (args y)).
Definition closed y:= Frame.closed (args y).

Lemma push y ys : pending (y::ys)=pending ys++args y.
Proof. unfold pending. cbn [rev]. rewrite map_app,concat_app. cbn [concat map]. now rewrite app_nil_r. Qed.

Lemma closed_pending ys : Forall closed ys -> Frame.closed (pending ys).
Proof. induction 1;[constructor|]. rewrite push. now apply Forall_app. Qed.

Print Assumptions push.
Print Assumptions closed_pending.
