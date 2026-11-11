(** Checked key loading followed by the actual hash and Lemire home instructions. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowHash AguaLArenaGrowPlaceCode AguaLArenaGrowPrepareCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaGrowHash AguaLArenaGrowPlaceCode AguaLArenaGrowPrepareCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowPrepareHead.
Local Opaque U W add mul.
Theorem top_key_success p k sa s r t : step p k (topKey sa) s=Ok (r,t) ->
  r=Normal /\ t=setLoc s 10 (topKeyWord sa s).
Proof.
  cbn [topKey growSlotAddress step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0)))
    (U (add (add (locals s 5) (mul (locals s 3) (W 2))) (W 1)))) as [q|] eqn:Read;
    cbn [bind]; [|discriminate].
  intro Run; inversion Run; subst; split; [reflexivity|].
  unfold topKeyWord,growSlotWord,readWord,getD; rewrite Read; reflexivity.
Qed.
Theorem top_ready_success p k sa kind s r t : step p k (topReadyCode sa kind) s=Ok (r,t) ->
  r=Normal /\ t=topReadyState sa kind s.
Proof.
  cbn [topReadyCode step]; destruct (step p k (topKey sa) s) as [[signal mid]|err] eqn:Key;
    cbn [bind]; [|discriminate].
  destruct (top_key_success p k sa s signal mid Key) as [Signal State]; subst signal mid.
  rewrite grow_hash_run; cbn [bind step evalE topHomeExpr evalBin];
    rewrite grow_hash_value,(grow_hash_other kind _ 1) by discriminate.
  intro Run; injection Run as Signal State; split; [symmetry; exact Signal|].
  unfold topReadyState,topHomeWord; cbn [setLoc locals Nat.eqb] in State; symmetry; exact State.
Qed.
Theorem top_ready_heap sa kind s : heap (topReadyState sa kind s)=heap s.
Proof. unfold topReadyState; cbn [setLoc heap]; rewrite grow_hash_heap; reflexivity. Qed.
Theorem top_ready_other sa kind s j : j<>10%nat -> j<>11%nat -> j<>12%nat ->
  j<>15%nat -> j<>16%nat -> j<>17%nat -> locals (topReadyState sa kind s) j=locals s j.
Proof.
  intros Key Hash Home A B C; unfold topReadyState; cbn [setLoc locals].
  rewrite (proj2 (Nat.eqb_neq j 12) Home),grow_hash_other by assumption.
  cbn [setLoc locals]; rewrite (proj2 (Nat.eqb_neq j 10) Key); reflexivity.
Qed.
Theorem top_ready_key sa kind s : locals (topReadyState sa kind s) 10=topKeyWord sa s.
Proof. unfold topReadyState; cbn [setLoc locals Nat.eqb]; rewrite grow_hash_other by discriminate; reflexivity. Qed.
Theorem top_ready_hash sa kind s : locals (topReadyState sa kind s) 11=growthHash kind (topKeyWord sa s).
Proof. unfold topReadyState; cbn [setLoc locals Nat.eqb]; rewrite grow_hash_value; reflexivity. Qed.
Theorem top_ready_home sa kind s : locals (topReadyState sa kind s) 12=topHomeWord sa kind s.
Proof. reflexivity. Qed.
Print Assumptions top_ready_success.
End AguaLArenaGrowPrepareHead.
