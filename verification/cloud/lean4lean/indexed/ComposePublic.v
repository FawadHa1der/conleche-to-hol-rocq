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

From Joint Require ComposeCert ComposeAdmit ComposeInfer.
From Joint Require Import PrefixMatchBridge.

(** A checked history does not imply a well-formed query. Recover
    visibility separately, then identify the exact public threshold. *)
Definition price b w :=
  Nat.max (S (Nat.max 1 (ComposeInfer.level (D b) w))) (BottomCompare.bill (D b) (D b)).
Lemma cost b w :
  SpineInfer.cost (edges (D b) w) [] (ident b)=
    (Nat.max 1 (ComposeInfer.level (D b) w),returns (D b)).
Proof.
  induction w as [|j u ih];[reflexivity|].
  change (BottomCost.supplied (D b) (D b) (SpineInfer.cost (edges (D b) u) [] (ident b))=
    (Nat.max 1 (BottomCompare.bill (D b) (D b)),returns (D b))).
  rewrite ih. unfold BottomCost.supplied. cbn [fst snd].
  rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
  f_equal. destruct u;cbn [ComposeInfer.level];lia.
Qed.

Theorem checking b gs w f :
  let e:=table (D b) gs in
  check f e [] empty_context (calls w (body (ident b))) (paint (D b))=
  if 2<=?f then
    if ComposeAdmit.test (length gs) w then
      if price b w<=?f then Accept tt else Decline OutOfFuel
    else Reject UnknownConstant
  else Decline OutOfFuel.
Proof.
  intro e. unfold ComposeAdmit.test.
  destruct (forallb _ w) eqn:dec.
  - apply ComposeInfer.inside in dec.
    rewrite (spine (D b)),(@SpineInfer.checking _ _ [] _ _ _ (@found (D b) gs _ dec)),cost.
    unfold BottomCheck.price,BottomCheck.decision,price. cbn [fst snd].
    rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
    set (n:=S (Nat.max 1 (ComposeInfer.level (D b) w))).
    assert (h:2<=n) by (unfold n;lia).
    rewrite Nat.max_assoc,(Nat.max_l n 2 h).
    destruct (Nat.leb_spec 2 f);[destruct (_<=?f);reflexivity|].
    destruct (Nat.leb_spec (Nat.max n (BottomCompare.bill (D b) (D b))) f);[lia|reflexivity].
  - unfold check. rewrite BottomCheck.sort. destruct f as [|[|n]];try reflexivity.
    cbn [Syntax.bind Nat.leb].
    assert (bad:~below (length gs) w) by now rewrite <-ComposeInfer.inside,dec.
    assert (miss:infer (S (S n)) e [] empty_context (calls w (body (ident b)))=Reject UnknownConstant)
      by exact (@ComposeInfer.missing (D b) gs w _ n empty_context bad).
    now rewrite miss.
Qed.

Lemma accepted b gs w f :
  check f (table (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt <->
    below (length gs) w /\ price b w<=f.
Proof.
  rewrite checking. unfold ComposeAdmit.test. rewrite <-ComposeInfer.inside.
  assert (le:2<=price b w) by (unfold price;lia).
  destruct (Nat.leb_spec 2 f),(forallb _ w),(Nat.leb_spec (price b w) f);
    split;try discriminate;try reflexivity;try (intros [_ lt];lia);
    try (intros [bad _];discriminate);auto.
Qed.
Definition charge b gs w := Nat.max (ComposeAdmit.limit (D b) gs) (price b w).
Definition executes b gs w f :=
  exists e,check_declarations f [] (inputs (D b) gs)=Accept e /\
    check f e [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt.

Theorem public b gs w f :
  executes b gs w f <->
    ComposeData.valid gs /\ below (length gs) w /\ charge b gs w<=f.
Proof.
  unfold executes,charge. rewrite Nat.max_lub_iff.
  split.
  - intros [e [history check]]. apply ComposeAdmit.public in history as [ok [enough ->]].
    apply accepted in check. tauto.
  - intros [ok [vis [enough room]]]. exists (table (D b) gs).
    rewrite ComposeAdmit.public,accepted. auto.
Qed.

From LeanPort Require Import SemanticModel DeclarativeTyping.
From Joint Require Import BottomWorld.

Theorem correspondence b gs w f :
  executes b gs w f <->
  charge b gs w<=f /\
  exists tr E, certified (table (D b) gs) tr E /\
    VHasType E 0 [] (ComposeCert.invoke w (VLam (A b) (VBVar 0))) (A (D b)).
Proof. rewrite public,ComposeCert.program. tauto. Qed.

Lemma cheap gs : ComposeAdmit.limit (D (leaf 0)) gs<=2.
Proof.
  induction gs as [|w gs ih];[exact (Nat.le_0_l _)|].
  apply Nat.max_lub;[destruct w;exact (Nat.le_refl _)|exact ih].
Qed.

Theorem fixed gs w : charge (leaf 0) gs w=2.
Proof.
  unfold charge. rewrite Nat.max_r;[destruct w;reflexivity|].
  destruct w;exact (cheap gs).
Qed.

Print Assumptions cost.
Print Assumptions checking.
Print Assumptions accepted.
Print Assumptions public.
Print Assumptions correspondence.
Print Assumptions cheap.
Print Assumptions fixed.
