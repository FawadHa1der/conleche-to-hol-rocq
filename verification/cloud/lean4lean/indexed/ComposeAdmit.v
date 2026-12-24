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

From Joint Require Import ComposeInfer.
From LeanPort Require Import Primitives.
From Joint Require ComposeCert GateAdmit.

Definition price a w :=
  Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a)).
Definition test n w := forallb (fun i=>i<?n) w.
Lemma two a w : 2<=price a w.
Proof. unfold price. lia. Qed.

Lemma inference a gs w n :
  infer (S (S n)) (table a gs) [] empty_context (value a w)=
  if test (length gs) w then
    if Nat.max 1 (level a w)<=?S n then Accept (paint (D a)) else Decline OutOfFuel
  else Reject UnknownConstant.
Proof.
  pose proof (@BottomInfer.binding (table a gs) (S n) empty_context a _
    (sample_of a gs w) (@inner a gs w n)) as run.
  change (infer (S (S n)) (table a gs) [] empty_context (value a w)=
    BottomCost.answer (S n) (bind_cost a (sample_of a gs w))) in run.
  rewrite run. unfold BottomCost.answer,sample_of,test.
  destruct (forallb _ w);reflexivity.
Qed.

Theorem checking a gs w f :
  check f (table a gs) [] empty_context (value a w) (paint (D a))=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept tt else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  unfold check. rewrite BottomCheck.sort.
  destruct f as [|[|n]];try reflexivity. cbn [Syntax.bind Nat.leb].
  rewrite inference. destruct (test _ _);[|reflexivity].
  unfold price. destruct (Nat.leb_spec (Nat.max 1 (level a w)) (S n)).
  - cbn [Syntax.bind]. rewrite BottomCheck.conversion,(proj2 (BottomCompare.agrees _ _) eq_refl).
    destruct (Nat.leb_spec (BottomCompare.bill (D a) (D a)) (S (S n))),
      (Nat.leb_spec (Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a))) (S (S n)));
      try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (S (Nat.max 1 (level a w))) (BottomCompare.bill (D a) (D a))) (S (S n)));[lia|reflexivity].
Qed.

Theorem step a gs w f :
  admit f (table a gs) (request a (length gs) w)=
    if 2<=?f then
      if test (length gs) w then
        if price a w<=?f then Accept (table a (w::gs)) else Decline OutOfFuel
      else Reject UnknownConstant
    else Decline OutOfFuel.
Proof.
  unfold request,exposed,submit,admit,checked_constant.
  rewrite BottomEntry.head,ComposeTable.fresh by lia.
  rewrite HorizonAdmit.ordinary by reflexivity.
  destruct (2<=?f) eqn:enough;[|reflexivity]. cbn [Syntax.bind].
  rewrite (GateAdmit.scope_of_read (ComposeCert.read_value a w)),checking,enough.
  destruct (test _ _),(price a w<=?f);reflexivity.
Qed.

Lemma insert a gs w f out :
  admit f (table a gs) (request a (length gs) w)=Accept out <->
  below (length gs) w /\ price a w<=f /\ out=table a (w::gs).
Proof.
  rewrite step. pose proof (two a w). rewrite <-inside. unfold test.
  destruct (Nat.leb_spec 2 f), (forallb _ w), (Nat.leb_spec (price a w) f);
    split;try discriminate;try (intros [_ [le _]];lia);try (intros [bad _];discriminate);
    try (intros [_ [_ ->]];reflexivity).
  intro eq. injection eq as <-. auto.
Qed.

Fixpoint limit a (gs:graph) :=
  match gs with []=>0 | w::xs=>Nat.max (price a w) (limit a xs) end.

Theorem public a gs f out :
  check_declarations f [] (inputs a gs)=Accept out <->
  valid gs /\ limit a gs<=f /\ out=table a gs.
Proof.
  induction gs as [|w gs ih] in out|-*.
  - split;[intro eq;injection eq as <-;split;[exact I|split;[apply Nat.le_0_l|reflexivity]]|].
    intros [_ [_ ->]]. reflexivity.
  - cbn [inputs valid limit]. rewrite AfterRun.snoc,Nat.max_lub_iff.
    split.
    + intros [mid [old next]]. apply ih in old as [ok [free ->]]. apply insert in next. tauto.
    + intros [[hit ok] [[le room] eq]]. exists (table a gs).
      rewrite ih,insert. auto.
Qed.

Print Assumptions two.
Print Assumptions inference.
Print Assumptions checking.
Print Assumptions step.
Print Assumptions insert.
Print Assumptions public.
