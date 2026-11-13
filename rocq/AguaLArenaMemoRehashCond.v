(** The actual checked, short-circuit rehash condition agrees with the
    live/non-tombstone predicate over the source memory model. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLArenaMemoGeometry AguaLArenaMemoMoveCode AguaLArenaMemoRehashCode AguaLArenaMemoRehashModel.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLArenaMemoGeometry AguaLArenaMemoMoveCode AguaLArenaMemoRehashCode AguaLArenaMemoRehashModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashCond.
Local Opaque U W add mul eqb evalBin readWord.
Theorem memo_rehash_cond array s b : evalC (memoRehashCond array) s=Ok b ->
  memoRehashLive array (heap s) (locals s 6) (locals s 3)=b.
Proof.
  intro Run;unfold memoRehashCond in Run;cbn [evalC evalE evalCmp bind memoMoveOldIndex] in Run.
  change (evalBin BMul (locals s 3) (W 4)) with (mul (locals s 3) (W 4)) in Run.
  destruct (ld64 (heap s) (tier0 array) (mul (locals s 3) (W 4))) as [stamp|error] eqn:Read;cbn [bind evalCmp] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Stamp.
  unfold memoRehashLive,memoRecordWord,memoAddress;rewrite add_zero,Stamp.
  destruct (eqb stamp (locals s 6)) eqn:Live;cbn [bind andb] in Run |- *.
  - change (evalBin BAdd (mul (locals s 3) (W 4)) (W 1)) with (add (mul (locals s 3) (W 4)) (W 1)) in Run.
    destruct (ld64 (heap s) (tier0 array) (add (mul (locals s 3) (W 4)) (W 1))) as [key|error] eqn:ReadKey;cbn [bind evalCmp] in Run;[|discriminate].
    rewrite (front_id_ld64 _ _ _ _ ReadKey);injection Run;auto.
  - injection Run;auto.
Qed.
Print Assumptions memo_rehash_cond.
End AguaLArenaMemoRehashCond.
