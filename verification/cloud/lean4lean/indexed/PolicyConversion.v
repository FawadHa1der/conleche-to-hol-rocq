(** Proof irrelevance compares both applications before reaching the
    native hook in lazy delta. Even public conversion succeeds exactly
    at the following threshold, despite the permanent WHNF decline. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf BottomCompare
  BottomSelfRaw PolicyNative PolicyNativeType.
From Joint Require ReferenceInfer CrossBase BottomSelfPublic BottomCheck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma read_call b d g n x :
  read (table b d) g (S n) (EApp (EConst (hook d) []) x)=
  match n with 0 => Decline OutOfFuel | S _ => Accept (paint (D b)) end.
Proof.
  change (infer_step (checker n (table b d) []) n (table b d) [] false g
          (EApp (ReferenceInfer.ref (hook d)) x) =
          match n with 0 => Decline OutOfFuel | S _ => Accept (paint (D b)) end).
  cbn [infer_step].
  rewrite (@ReferenceInfer.lookup _ _ _ _ _ n g false (op b d)).
  cbn [Syntax.bind].
  destruct n as [|n];[reflexivity|].
  change (paint (D (D b))) with (EPi NameAnon BDefault (paint (D b)) (paint (D b))).
  rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold instantiate. now rewrite BottomView.subst.
Qed.

Theorem convert b d g f :
  defeq f (table b d) [] g (applied d) (inline b d) =
    if fee (D b) (D b)<=?f then Accept true else Decline OutOfFuel.
Proof.
  rewrite <-(proj2 (agrees (D b) (D b)) eq_refl).
  apply raw;[reflexivity| |destruct d;reflexivity|reflexivity|left|intro|intro].
  - unfold inline. cbn [core_supported]. now rewrite BottomSelf.support.
  - apply read_call.
  - apply read_call.
  - apply read_call.
Qed.

Theorem checked b d f :
  check_defeq f (table b d) [] empty_context (applied d) (inline b d) =
  if fee (D b) (D b)<=?f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_defeq. rewrite infer_named,infer_inline.
  unfold BottomSelfPublic.bind_fuel. fold (D b).
  destruct (Nat.leb_spec (S (bill (D b) (D b))) f).
  - cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (agrees _ _) eq_refl),convert.
    destruct (Nat.leb_spec (bill (D b) (D b)) f);[|lia].
    destruct (fee (D b) (D b)<=?f);reflexivity.
  - destruct (Nat.leb_spec (fee (D b) (D b)) f);[unfold fee in *;lia|reflexivity].
Qed.

Print Assumptions read_call.
Print Assumptions convert.
Print Assumptions checked.
