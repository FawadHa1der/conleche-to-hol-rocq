(** Resolve the allocation cursor and both generated capacity checks.
    The next command copies the two bytes, which is outside this result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiInitialHeap
  AguaLAbiBinaryValues AguaLBceState AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind
  AguaLCheckLoadedNanonPush X64NanonPushReads X64RomScanSource AguaCheckerTable.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiInitialHeap
  AguaLAbiBinaryValues AguaLBceState AguaLCheckLoadedPresize AguaLCheckLoadedNanonFind
  AguaLCheckLoadedNanonPush X64NanonPushReads X64RomScanSource.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomArenaSource.

Definition arenaTail :=
  match scanAccepted with
  | Seq _ (Seq _ (Seq _ (Seq _ (Ite _ _ (Seq _ (Ite _ _ tail)))))) => tail
  | _ => Skip end.
Definition arenaLen := Len64T 0 (Var 10).
Definition arenaOffsetBad := Compare Ult arenaLen (Var 11).
Definition arenaSizeBad := Compare Ult (Binary BSub arenaLen (Var 11)) (Var 7).
Lemma generated_arena_shape :
  scanAccepted = Seq Skip (Seq (Assign 8 (Ld64 1 (Const (W 0))))
    (Seq (Assign 10 (Binary BShr (Var 8) (Const (W 40))))
    (Seq (Assign 11 (Binary BAnd (Var 8) (Const (W 1099511627775))))
      (Ite arenaOffsetBad (Stop (Const (W 0)))
        (Seq Skip (Ite arenaSizeBad (Stop (Const (W 0))) arenaTail)))))).
Proof. reflexivity. Qed.

Lemma arena_size : abiSizeZ checkerTable (tier0 0) = 4294967296.
Proof. vm_compute. reflexivity. Qed.
Local Opaque scanAccepted arenaTail presized checkerTable.
Lemma arena_words input pins :
  Z.of_nat (List.length (words (nanonPushed input pins) (tier0 0))) = 4294967296.
Proof. unfold nanonPushed. rewrite !size_set64, word_size. exact arena_size. Qed.

Lemma cursor_count_write m v :
  ld64 (set64 m (tier0 1) (W 34) v) (tier0 1) (W 0) =
  ld64 m (tier0 1) (W 0).
Proof.
  change (checked (getZ (setZ (words m (tier0 1)) 34 v) 0) =
    checked (getZ (words m (tier0 1)) 0)).
  destruct (words m (tier0 1)); reflexivity.
Qed.
Lemma cursor_zero input pins :
  ld64 (nanonPushed input pins) (tier0 1) (W 0) = Ok (W 0).
Proof.
  unfold nanonPushed. rewrite cursor_count_write.
  unfold ld64. rewrite !ConLeche.AguaLArenaWriteRecord.AguaLArenaWriteRecord.words_set64_other by discriminate.
  change (ld64 (presized input pins) (tier0 1) (W 0) = Ok (W 0)).
  apply presized_zero_read.
  - cbn [In]. unfold tier0. intuition discriminate.
  - rewrite (proj2 nanon_sizes). change (0 < 256). lia.
Qed.
Local Opaque nanonPushed.
Definition arenaLocals s ptr tier pos := setLoc (setLoc (setLoc s 8 ptr) 10 tier) 11 pos.
(** Keep the remainder abstract while calculating the three local writes.
    This avoids reducing the arena length in the following conditionals. *)
Lemma write_locals p k s rest :
  ld64 (heap s) (tier0 1) (W 0) = Ok (W 0) ->
  step p k (Seq Skip (Seq (Assign 8 (Ld64 1 (Const (W 0))))
    (Seq (Assign 10 (Binary BShr (Var 8) (Const (W 40))))
    (Seq (Assign 11 (Binary BAnd (Var 8) (Const (W 1099511627775)))) rest)))) s =
  step p k rest (arenaLocals s (W 0) (W 0) (W 0)).
Proof.
  intro Read. cbn [step evalE bind]. rewrite Read. reflexivity.
Qed.
Definition ArenaCorrespondence input pins ptr tier pos :=
  forall p k (loc : nat -> word), loc 7%nat = W 2 ->
    let s := State (nanonPushed input pins) loc in
    step p k scanAccepted s = step p k arenaTail (arenaLocals s ptr tier pos).
Theorem generated_arena input pins :
  ArenaCorrespondence input pins (W 0) (W 0) (W 0).
Proof.
  intros p k loc Size s.
  pose (after := arenaLocals s (W 0) (W 0) (W 0)).
  assert (Length : len64 (nanonPushed input pins) (tier0 0) = W 4294967296).
  { unfold len64. now rewrite arena_words. }
  assert (Offset : evalC arenaOffsetBad after = Ok false).
  { change (Ok (evalCmp Ult (len64 (nanonPushed input pins) (tier0 0)) (W 0)) = Ok false).
    rewrite Length. reflexivity. }
  assert (Space : evalC arenaSizeBad after = Ok false).
  { change (Ok (evalCmp Ult (evalBin BSub (len64 (nanonPushed input pins) (tier0 0)) (W 0))
      (loc 7%nat)) = Ok false). rewrite Size, Length. reflexivity. }
  rewrite generated_arena_shape, write_locals by apply cursor_zero.
  fold after. cbn [step]. rewrite Offset. cbn [bind step]. rewrite Space. reflexivity.
Qed.

End X64RomArenaSource.
