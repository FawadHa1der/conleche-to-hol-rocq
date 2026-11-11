(** Exact ktopBody/ktopL source and its initial checked value load. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowPlaceCode
  AguaLArenaGrowTop AguaLArenaGrowUpModel.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowPlaceCode AguaLArenaGrowTop AguaLArenaGrowUpModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowSweepCode.
Definition sweepLoad sa := Seq (Assign 3 (Binary BSub (Var 3) (Const (W 1))))
  (Assign 9 (Ld64T sa (Var 0) (growSlotAddress 3))).
Definition sweepBody sa kind := Seq (Assign 3 (Binary BSub (Var 3) (Const (W 1))))
  (Seq (Assign 9 (Ld64T sa (Var 0) (growSlotAddress 3)))
    (Ite (Compare Ult (Var 14) (Var 9)) (topBlock sa kind) Skip)).
Definition sweepLoop sa kind := While (Compare Ne (Var 3) (Const (W 0))) (sweepBody sa kind).
Definition sweepLoadState sa s := setLoc (setLoc s 3 (sub (locals s 3) (W 1))) 9
  (upRead (heap s) (tierA sa (locals s 0)) (locals s 5) (sub (locals s 3) (W 1))).
Local Opaque U W add sub mul.
Theorem sweep_load_success p k sa s r t : step p k (sweepLoad sa) s=Ok (r,t) ->
  r=Normal /\ t=sweepLoadState sa s.
Proof.
  cbn [sweepLoad step evalE growSlotAddress evalBin bind setLoc heap locals Nat.eqb]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0)))
    (U (add (locals s 5) (mul (sub (locals s 3) (W 1)) (W 2))))) as [value|] eqn:Read;
    cbn [bind]; [|discriminate].
  intro Run; inversion Run; subst; split; [reflexivity|].
  unfold sweepLoadState,upRead,readWord,getD; rewrite Read; reflexivity.
Qed.
Lemma sweep_body_split p k sa kind s : step p k (sweepBody sa kind) s=
  step p k (Seq (sweepLoad sa) (Ite (Compare Ult (Var 14) (Var 9)) (topBlock sa kind) Skip)) s.
Proof. cbn [sweepBody sweepLoad step evalE evalBin bind]; reflexivity. Qed.
Print Assumptions sweep_load_success.
End AguaLArenaGrowSweepCode.
