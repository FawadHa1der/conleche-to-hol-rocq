(** Successful original upward-scan loads and increments, including their
    checked-load evidence and exact local-variable updates. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaGrowUpCode AguaLArenaGrowUpModel.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowUpCode AguaLArenaGrowUpModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowUpStep.
Definition upLoadState sa s := setLoc s 7 (upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (locals s 12)).
Definition upBodyState sa s := upLoadState sa (setLoc s 12 (add (locals s 12) (W 1))).
Definition UpLoaded sa s := locals s 7=upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (locals s 12).
Lemma mark_unsigned : U (W 9223372036854775808)=halfModulus. Proof. reflexivity. Qed.
Local Opaque U W add mul.
Theorem up_load_success p k sa s r t : step p k (upLoad sa) s=Ok (r,t) ->
  r=Normal /\ t=upLoadState sa s.
Proof.
  cbn [upLoad step evalE upAddress evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (add (locals s 5) (mul (locals s 12) (W 2))))) as [value|] eqn:Read;
    cbn [bind]; [|discriminate].
  intro Run; inversion Run; subst; split; [reflexivity|].
  unfold upLoadState,upRead,readWord,getD; rewrite Read; reflexivity.
Qed.
Theorem up_body_success p k sa s r t : step p k (upBody sa) s=Ok (r,t) ->
  r=Normal /\ t=upBodyState sa s.
Proof. cbn [upBody step evalE evalBin bind]; apply up_load_success. Qed.
Theorem up_guard_value s : evalC upGuard s=
  Ok (upContinue (locals s 14) (locals s 1) (locals s 7) (locals s 12)).
Proof.
  cbn [upGuard evalC evalE evalCmp evalBin bind]; rewrite mark_unsigned; unfold upContinue.
  destruct (U (locals s 14)<?U (locals s 7)),(U (locals s 7)<?halfModulus); reflexivity.
Qed.
Theorem up_body_loaded sa s : UpLoaded sa (upBodyState sa s).
Proof. reflexivity. Qed.
Theorem up_body_other sa s j : j<>7%nat -> j<>12%nat -> locals (upBodyState sa s) j=locals s j.
Proof.
  intros Seven Twelve; cbn [upBodyState upLoadState setLoc locals];
    rewrite (proj2 (Nat.eqb_neq j 7) Seven),(proj2 (Nat.eqb_neq j 12) Twelve); reflexivity.
Qed.
Print Assumptions up_body_success.
End AguaLArenaGrowUpStep.
