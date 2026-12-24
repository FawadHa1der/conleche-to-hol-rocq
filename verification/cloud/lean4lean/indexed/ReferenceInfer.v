(** Look up a real global declaration. The checker consults its
    declared type during inference, including when no body was
    installed. This does not assert reduction or successful admission. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require Import PrefixMatchAlias BottomSelf BottomCompare.
From Joint Require AtomCost BottomCost BottomInfer BottomCheck BottomSelfBill BottomSelfPublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ref n := EConst n [].
Definition call n b := EApp (ref n) (body (ident b)).
Definition present env n s a :=
  find_decl n env=Some (entry s n [] (paint (arr a a)) (body (ident a))).

Lemma lookup env n s ty value f g mode :
  find_decl n env=Some (entry s n [] ty value) ->
  infer_step (checker f env []) f env [] mode g (ref n)=Accept ty.
Proof.
  intro hit. unfold ref. cbn [infer_step]. unfold get_constant. rewrite hit.
  destruct s;reflexivity.
Qed.

Theorem constant env n s a g f : present env n s a ->
  infer f env [] g (ref n)=
    if 1<=?f then Accept (paint (arr a a)) else Decline OutOfFuel.
Proof.
  intro hit. destruct f as [|f];[reflexivity|].
  exact (@lookup env n s _ _ f g true hit).
Qed.

(** No assumption on the argument. The global head is checked in
    the same step as the application. Its sample has internal cost
    zero, compared with one for a local identity. *)
Lemma application env n s ty value G t f :
  find_decl n env=Some (entry s n [] (paint ty) value) ->
  infer f env [] (ctx G) (EApp (ref n) (body t)) =
  let y := BottomCost.apply_cost (0,AtomCost.returns ty) (BottomCost.analyze G t) in
  if S (fst y)<=?f then BottomCost.outcome (snd y) else Decline OutOfFuel.
Proof.
  intro hit. destruct f as [|f];[reflexivity|].
  exact (@BottomInfer.application env f (ctx G) (ref n) bottom t
    (0,AtomCost.returns ty) (BottomCost.analyze G t)
    (@lookup env n s _ _ f (ctx G) true hit) (BottomInfer.cost env f G t)).
Qed.

Lemma absorbed a x :
  BottomCost.apply_cost (0,AtomCost.returns (arr a a)) x =
  BottomCost.apply_cost (1,AtomCost.returns (arr a a)) x.
Proof.
  destruct x as [i [b|e]];unfold BottomCost.apply_cost,BottomCost.supplied;
    cbn [fst snd];f_equal;lia.
Qed.

Theorem inline env n s a G t f : present env n s a ->
  infer f env [] (ctx G) (EApp (ref n) (body t)) =
  infer f env [] (ctx G) (body (Arrows.app (ident a) t)).
Proof.
  intro hit. rewrite (@application env n s (arr a a) _ G t f hit).
  rewrite absorbed,BottomInfer.public. reflexivity.
Qed.

Theorem checked_inline env n s a G t f ty : present env n s a ->
  check f env [] (ctx G) (EApp (ref n) (body t)) ty =
  check f env [] (ctx G) (body (Arrows.app (ident a) t)) ty.
Proof.
  intro hit. unfold check. now rewrite (@inline env n s a G t f hit).
Qed.

Theorem public env n s a G b f : present env n s a ->
  infer f env [] (ctx G) (call n b) =
    if S (bill a (arr b b)) <=? f then
      if same a (arr b b) then Accept (paint a) else Reject TypeMismatch
    else Decline OutOfFuel.
Proof.
  intro hit. unfold call. rewrite (@inline env n s a G _ f hit).
  apply BottomSelfPublic.public.
Qed.

Theorem mismatch env n s a G f : present env n s a ->
  infer f env [] (ctx G) (call n a) =
    if 6+L a <=? f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  intro hit. unfold call. rewrite (@inline env n s a G _ f hit).
  apply BottomSelfPublic.mismatch.
Qed.

Theorem retag env n s a G f : present env n s (arr a a) ->
  infer f env [] (ctx G) (call n a) =
    if BottomSelfPublic.bind_fuel a <=? f
    then Accept (paint (arr a a)) else Decline OutOfFuel.
Proof.
  intro hit. unfold call. rewrite (@inline env n s _ G _ f hit).
  apply BottomSelfPublic.retag.
Qed.

Theorem no_header env n s a G f t : present env n s a ->
  check f env [] (ctx G) (call n a) (paint t) =
    if 6+L a <=? f then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  intro hit. unfold call. rewrite (@checked_inline env n s a G _ f _ hit).
  apply BottomSelfPublic.no_header.
Qed.

Theorem header env n s a G f : present env n s (arr a a) ->
  check f env [] (ctx G) (call n a) (paint (arr a a)) =
    if BottomSelfPublic.bind_fuel a <=? f then Accept tt else Decline OutOfFuel.
Proof.
  intro hit. unfold call. rewrite (@checked_inline env n s _ G _ f _ hit).
  apply BottomSelfPublic.header.
Qed.

Print Assumptions lookup.
Print Assumptions constant.
Print Assumptions application.
Print Assumptions absorbed.
Print Assumptions inline.
Print Assumptions checked_inline.
Print Assumptions public.
Print Assumptions mismatch.
Print Assumptions retag.
Print Assumptions no_header.
Print Assumptions header.
