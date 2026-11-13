(** Actual resolved loads compare the tagged pool words. The one-tier
    conditions come from sliceRes, not from an assumed pool interpretation. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool
  AguaLArenaPoolAddress AguaLArenaPoolEquality AguaLArenaStringReadCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolEquality AguaLArenaStringReadCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLimbsResolved.
Definition LimbsResolved s :=
  locals s 4=poolTier (locals s 0) /\ locals s 5=poolIndex (locals s 0) /\
  locals s 6=poolTier (locals s 1) /\ locals s 7=poolIndex (locals s 1) /\
  U (poolIndex (locals s 0))+U (locals s 2)<=1099511627776 /\
  U (poolIndex (locals s 1))+U (locals s 2)<=1099511627776.
Definition limbsEqAt s := poolEq (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3).
Local Opaque U W.
Theorem limbs_compare_read s different : LimbsResolved s -> U (locals s 3)<U (locals s 2) ->
  evalC limbsCompare s=Ok different -> different=negb (eqb
    (poolRead (heap s) (add (locals s 0) (locals s 3)))
    (poolRead (heap s) (add (locals s 1) (locals s 3)))).
Proof.
  intros [TA [XA [TB [XB [BoundA BoundB]]]]] Less.
  unfold limbsCompare; cbn [evalC evalCmp evalE evalBin bind]; fold add; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA 0 (locals s 4))) (U (add (locals s 5) (locals s 3)))) as [a|] eqn:A;
    cbn [bind]; [|discriminate].
  destruct (getZ (words (heap s) (tierA 0 (locals s 6))) (U (add (locals s 7) (locals s 3)))) as [b|] eqn:B;
    cbn [bind]; [|discriminate].
  intro Run; injection Run as Same; subst different.
  rewrite !pool_read_resolved by lia; rewrite <-TA,<-XA,<-TB,<-XB.
  unfold readWord,getD; rewrite A,B; reflexivity.
Qed.
Definition limbsAdvance s := setLoc s 3 (add (locals s 3) (W 1)).
Theorem limbs_advance_resolved s : LimbsResolved s -> LimbsResolved (limbsAdvance s).
Proof. exact (fun H=>H). Qed.
Theorem limbs_eq_advance s : U (locals s 3)<U (locals s 2) ->
  poolRead (heap s) (add (locals s 0) (locals s 3))=poolRead (heap s) (add (locals s 1) (locals s 3)) ->
  limbsEqAt s=limbsEqAt (limbsAdvance s).
Proof. unfold limbsEqAt; intros Less Same; apply pool_eq_same; assumption. Qed.
Print Assumptions limbs_compare_read.
End AguaLArenaLimbsResolved.
