(** The actual checked old-record reads save the keys and value before the
    destination search. No total-read assumption replaces those checks. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLArenaMemoGeometry AguaLArenaMemoFreeCode AguaLArenaMemoMoveCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
  AguaLArenaMemoGeometry AguaLArenaMemoFreeCode AguaLArenaMemoMoveCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMovePrepare.
Definition memoMoveRead array s offset := readWord (heap s) (tier0 array) (memoAddress (locals s 3) offset).
Definition memoMoveStart array s := setLoc (setLoc (setLoc s 10 (memoMoveRead array s 1))
  11 (memoMoveRead array s 2)) 12 (memoMoveRead array s 3).
Lemma memo_move_start_heap array s : heap (memoMoveStart array s)=heap s. Proof. reflexivity. Qed.
Lemma memo_move_start_key1 array s : locals (memoMoveStart array s) 10=memoMoveRead array s 1. Proof. reflexivity. Qed.
Lemma memo_move_start_key2 array s : locals (memoMoveStart array s) 11=memoMoveRead array s 2. Proof. reflexivity. Qed.
Lemma memo_move_start_value array s : locals (memoMoveStart array s) 12=memoMoveRead array s 3. Proof. reflexivity. Qed.
Lemma memo_move_start_other array s x : x<>10%nat -> x<>11%nat -> x<>12%nat ->
  locals (memoMoveStart array s) x=locals s x.
Proof. intros X Y Z;unfold memoMoveStart;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y),(proj2 (Nat.eqb_neq _ _) Z);reflexivity. Qed.
Local Opaque U W add mul evalBin readWord memoFreeBlock memoMoveWrite.
Theorem memo_move_prepared p k array s r final : step p k (memoMoveBlock array) s=Ok(r,final) ->
  step p k (Seq (memoFreeBlock array) (memoMoveWrite array)) (memoMoveStart array s)=Ok(r,final).
Proof.
  intro Run;unfold memoMoveBlock in Run;cbn [step evalE bind memoMoveOldIndex] in Run.
  change (evalBin BAdd (evalBin BMul (locals s 3) (W 4)) (W 1)) with (memoAddress (locals s 3) 1) in Run.
  destruct (ld64 (heap s) (tier0 array) (memoAddress (locals s 3) 1)) as [key1|error] eqn:Read1;cbn [bind] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read1) as Key1;rewrite <-Key1 in Run.
  cbn [setLoc heap locals Nat.eqb] in Run.
  change (evalBin BAdd (evalBin BMul (locals s 3) (W 4)) (W 2)) with (memoAddress (locals s 3) 2) in Run.
  destruct (ld64 (heap s) (tier0 array) (memoAddress (locals s 3) 2)) as [key2|error] eqn:Read2;cbn [bind] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read2) as Key2;rewrite <-Key2 in Run.
  cbn [setLoc heap locals Nat.eqb] in Run.
  change (evalBin BAdd (evalBin BMul (locals s 3) (W 4)) (W 3)) with (memoAddress (locals s 3) 3) in Run.
  destruct (ld64 (heap s) (tier0 array) (memoAddress (locals s 3) 3)) as [value|error] eqn:Read3;cbn [bind] in Run;[|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read3) as Value;rewrite <-Value in Run;exact Run.
Qed.
Print Assumptions memo_move_prepared.
End AguaLArenaMemoMovePrepare.
