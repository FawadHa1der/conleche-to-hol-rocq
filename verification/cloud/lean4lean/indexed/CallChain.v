(** Full public comparison of a repeated global call with its local
    argument. Include the raw comparison fee only on matching types.
    A chain of depth zero is a comparison of two local identities. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf PrefixMatchAlias.
From Joint Require Import BottomCompare BottomSelfRaw ReferenceWhnfChain.
From Joint Require BottomSelfBill BottomSelfPublic BottomRepair BottomCheck
  BottomDecision ReferenceInfer ReferenceWhnf ReferenceWhnfTyped CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import CallChainInfer.
From Joint Require CallChainRaw.

Definition answer f (x:nat * result unit) :=
  if fst x<=?f then snd x else Decline OutOfFuel.

Definition pair p (ok:bool) x y :=
  if ok then
    if same x y then (Nat.max p (fee x y),Accept tt)
    else (Nat.max p (bill x y),Reject TypeMismatch)
  else (p,Reject TypeMismatch).

Lemma finish env g f t u p ok x y :
  defeq f env [] g t u =
    (if fee x y<=?f then Accept (same x y) else Decline OutOfFuel) ->
  (if p<=?f then
    if ok:bool then
      ty <- defeq f env [] g (paint x) (paint y) ;;
      ignored <- require ty TypeMismatch ;;
      term <- defeq f env [] g t u ;;
      require term NotDefinitionallyEqual
    else Reject TypeMismatch
  else Decline OutOfFuel) = answer f (pair p ok x y).
Proof.
  intro raw. unfold answer,pair. rewrite BottomCheck.conversion,raw.
  destruct ok;[|reflexivity]. destruct (same x y);cbn [fst snd];rewrite BottomDecision.budget.
  - assert (le : bill x y<=fee x y) by (unfold fee;lia).
    destruct (p<=?f),(Nat.leb_spec (bill x y) f),(Nat.leb_spec (fee x y) f);try lia;reflexivity.
  - destruct (p<=?f),(bill x y<=?f);reflexivity.
Qed.

Definition left G a c b d :=
  match d with
  | 0 => BottomDecision.forecast G (ident b) (ident b)
  | S k => pair (price a c b k) (valid a c b k) c (arr b b)
  end.

Definition right G a c b d :=
  match d with
  | 0 => BottomDecision.forecast G (ident b) (ident b)
  | S k => pair (price a c b k) (valid a c b k) (arr b b) c
  end.

Section Lookup.
Variables (env:environment) (n:name) (s:style) (a c b:Arrows.tree) (v:expr).
Hypothesis hit : find_decl n env=Some (entry s n [] (paint (arr a c)) v).

Theorem forward G d f :
  check_defeq f env [] (ctx G) (nest n b d) (body (ident b)) =
    answer f (left G a c b d).
Proof.
  destruct d as [|d];[apply BottomDecision.public|]. cbn [left].
  rewrite <-(@finish env (ctx G) f (nest n b (S d)) (body (ident b)) _ _ _ _
    (@CallChainRaw.forward env n s a c b v hit (ctx G) d f)).
  unfold check_defeq. rewrite (@inference env n s a c b v hit G d f),BottomRepair.ident_type.
  pose proof (minimum a c b d).
  destruct (Nat.leb_spec (price a c b d) f),(Nat.leb_spec 2 f);try lia;try reflexivity.
  destruct (valid a c b d);reflexivity.
Qed.

Theorem backward G d f :
  check_defeq f env [] (ctx G) (body (ident b)) (nest n b d) =
    answer f (right G a c b d).
Proof.
  destruct d as [|d];[apply BottomDecision.public|]. cbn [right].
  rewrite <-(@finish env (ctx G) f (body (ident b)) (nest n b (S d)) _ _ _ _
    (@CallChainRaw.backward env n s a c b v hit (ctx G) d f)).
  unfold check_defeq. rewrite (@inference env n s a c b v hit G d f),BottomRepair.ident_type.
  pose proof (minimum a c b d).
  destruct (Nat.leb_spec (price a c b d) f),(Nat.leb_spec 2 f);try lia;try reflexivity.
  destruct (valid a c b d);reflexivity.
Qed.
End Lookup.

Lemma healed b d :
  pair (price (arr b b) (arr b b) b d) (valid (arr b b) (arr b b) b d)
    (arr b b) (arr b b) = (repair b,Accept tt).
Proof.
  unfold pair,price,valid,repair,fee. rewrite (proj2 (agrees _ _) eq_refl).
  change (R (arr b b)) with (S (R b)). destruct d;cbn [andb];f_equal;lia.
Qed.

Theorem checked env n s b v G d f :
  find_decl n env=Some (entry s n [] (paint (arr (arr b b) (arr b b))) v) ->
  let yes:=if repair b<=?f then Accept tt else Decline OutOfFuel in
  check_defeq f env [] (ctx G) (nest n b (S d)) (body (ident b))=yes /\
  check_defeq f env [] (ctx G) (body (ident b)) (nest n b (S d))=yes.
Proof.
  intro hit. cbv zeta.
  rewrite (@forward env n s (arr b b) (arr b b) b v hit G (S d) f),
    (@backward env n s (arr b b) (arr b b) b v hit G (S d) f).
  cbn [left right]. now rewrite healed.
Qed.

Print Assumptions finish.
Print Assumptions forward.
Print Assumptions backward.
Print Assumptions healed.
Print Assumptions checked.
