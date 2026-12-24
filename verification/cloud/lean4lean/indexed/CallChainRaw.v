(** Any named unary operator with nondependent bottom-tree type.
    Raw comparison sees just the declared codomain of the outer call,
    even when the actual argument fails the public type check. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Lookup.
Variables (env:environment) (n:name) (s:style) (a c b:Arrows.tree) (v:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a c)) v).

Lemma unchecked g d f :
  read env g f (nest n b (S d)) =
    if 2<=?f then Accept (paint c) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  change (infer_step (checker f env []) f env [] false g
    (EApp (ReferenceInfer.ref n) (nest n b d)) =
    if 2<=?S f then Accept (paint c) else Decline OutOfFuel).
  cbn [infer_step]. rewrite (@ReferenceInfer.lookup env n s _ _ f g false hit).
  destruct f as [|f];[reflexivity|]. cbn [Syntax.bind paint].
  rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold instantiate.
  now rewrite BottomView.subst.
Qed.

Theorem forward g d f :
  defeq f env [] g (nest n b (S d)) (body (ident b)) =
    if fee c (arr b b)<=?f then Accept (same c (arr b b)) else Decline OutOfFuel.
Proof.
  apply raw;[apply support|apply BottomSelf.support|reflexivity|reflexivity| | |].
  - left. now rewrite unchecked.
  - intro. now rewrite unchecked.
  - intro. unfold read. now rewrite unchecked_ident.
Qed.

Theorem backward g d f :
  defeq f env [] g (body (ident b)) (nest n b (S d)) =
    if fee (arr b b) c<=?f then Accept (same (arr b b) c) else Decline OutOfFuel.
Proof.
  apply raw;[apply BottomSelf.support|apply support|reflexivity|reflexivity| | |].
  - right. unfold read. now rewrite unchecked_ident.
  - intro. unfold read. now rewrite unchecked_ident.
  - intro. now rewrite unchecked.
Qed.
End Lookup.

Theorem repaired env n s a b v g d f :
  find_decl n env=Some (entry s n [] (paint (arr a (arr b b))) v) ->
  let yes := if repair b<=?f then Accept true else Decline OutOfFuel in
  defeq f env [] g (nest n b (S d)) (body (ident b))=yes /\
  defeq f env [] g (body (ident b)) (nest n b (S d))=yes.
Proof.
  intro hit. cbv zeta.
  rewrite (@forward env n s a _ b v hit g d f),(@backward env n s a _ b v hit g d f),
    (proj2 (agrees _ _) eq_refl).
  assert (p : fee (arr b b) (arr b b)=repair b).
  { unfold fee,repair. change (R (arr b b)) with (S (R b)). lia. }
  now rewrite p.
Qed.

Print Assumptions unchecked.
Print Assumptions forward.
Print Assumptions backward.
Print Assumptions repaired.
