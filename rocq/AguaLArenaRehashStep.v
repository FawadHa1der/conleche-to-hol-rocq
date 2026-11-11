(** Complete actual outer-range iteration: checked current-slot read,
    full displacement chain, then a single source cursor increment. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowPlaceCode
  AguaLArenaGrowUpModel AguaLArenaReinsertInnerStep AguaLArenaReinsertInnerLoop
  AguaLArenaRehashModel AguaLArenaRehashCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowPlaceCode AguaLArenaGrowUpModel
  AguaLArenaReinsertInnerStep AguaLArenaReinsertInnerLoop AguaLArenaRehashModel AguaLArenaRehashCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashStep.
Definition rehashRead sa s := upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (locals s 3).
Definition rehashSlotAt sa kind s := rehashSlot kind (tierA sa (locals s 0)) (locals s 1)
  (locals s 5) (locals s 14) (locals s 3) (locals s 8) (heap s).
Definition RehashFrame s t := forall j,j<>3%nat -> j<>6%nat -> j<>7%nat -> j<>8%nat -> j<>9%nat -> j<>10%nat ->
  j<>11%nat -> j<>12%nat -> j<>13%nat -> j<>15%nat -> j<>16%nat -> j<>17%nat -> locals t j=locals s j.
Local Opaque U W add mul.
Theorem rehash_load_success p k sa s r t : step p k (rehashLoad sa) s=Ok (r,t) ->
  r=Normal /\ t=setLoc s 9 (rehashRead sa s).
Proof.
  cbn [rehashLoad growSlotAddress step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (add (locals s 5) (mul (locals s 3) (W 2))))) as [v|] eqn:Read;
    cbn [bind]; [|discriminate].
  intro Run; injection Run as Signal State; subst r t; split; [reflexivity|].
  unfold rehashRead,upRead,readWord,getD; rewrite Read; reflexivity.
Qed.
Theorem rehash_slot_success p fuel sa kind s r t : step p (exec p fuel) (rehashSlotCode sa kind) s=Ok (r,t) ->
  r=Normal /\ rehashSlotAt sa kind s=Some (heap t,locals t 8) /\ InnerFrame s t.
Proof.
  intro Run; cbn [rehashSlotCode step] in Run.
  destruct (step p (exec p fuel) (rehashLoad sa) s) as [[signal mid]|err] eqn:Load;
    cbn [bind] in Run; [|discriminate].
  destruct (rehash_load_success p (exec p fuel) sa s signal mid Load) as [Signal State]; subst signal mid.
  change (exec p (Datatypes.S fuel) (AguaLArenaReinsertInnerCode.AguaLArenaReinsertInnerCode.innerLoop sa kind)
    (setLoc s 9 (rehashRead sa s))=Ok (r,t)) in Run.
  destruct (inner_loop_success p (Datatypes.S fuel) sa kind (setLoc s 9 (rehashRead sa s)) r t Run)
    as [Signal [Model [Done Frame]]].
  split; [exact Signal|]; split; [exact Model|]; unfold InnerFrame in *; intros j Nb X E V Q H J D A B C.
  rewrite Frame by assumption; cbn [setLoc locals]; rewrite (proj2 (Nat.eqb_neq j 9) V); reflexivity.
Qed.
Theorem rehash_body_success p fuel sa kind s r t : step p (exec p fuel) (rehashBody sa kind) s=Ok (r,t) ->
  r=Normal /\ rehashSlotAt sa kind s=Some (heap t,locals t 8) /\
  locals t 3=add (locals s 3) (W 1) /\ RehashFrame s t.
Proof.
  intro Run; cbn [rehashBody step] in Run.
  destruct (step p (exec p fuel) (rehashSlotCode sa kind) s) as [[signal mid]|err] eqn:Slot;
    cbn [bind] in Run; [|discriminate].
  destruct (rehash_slot_success p fuel sa kind s signal mid Slot) as [Signal [Model Frame]]; subst signal.
  cbn [step evalE evalBin bind] in Run; injection Run as Signal State; subst r t.
  split; [reflexivity|]; split; [exact Model|]; split.
  - change (add (locals mid 3) (W 1)=add (locals s 3) (W 1)); rewrite Frame by discriminate; reflexivity.
  - unfold RehashFrame; intros; cbn [setLoc locals]; rewrite (proj2 (Nat.eqb_neq j 3) H); apply Frame; assumption.
Qed.
Print Assumptions rehash_body_success.
End AguaLArenaRehashStep.
