(** Source operations between the final Copy8W write and intern_nstr. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
  AguaLCheckLoadedNanonPush AguaLCheckLoadedReader X64NanonPushReads X64RomCopyPrepSource.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
  AguaLCheckLoadedNanonPush AguaLCheckLoadedReader X64NanonPushReads X64RomCopyPrepSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCommitSource.
Definition stringArgs := [Var 2; Var 5; Var 4].
Definition stringArm :=
  match afterParent with
  | Seq _ (Seq (Ite _ (Seq _ arm) _) _) => arm
  | _ => Skip end.
Definition stringTail := match stringArm with Seq _ tail => tail | _ => Skip end.

Lemma generated_cursor_shape :
  afterCopy = Seq (St64 1 (Const (W 0)) (Binary BAdd (Var 8) (Var 7)))
    (Seq (Assign 5 (Var 8)) Skip).
Proof. reflexivity. Qed.
Lemma generated_string_shape :
  stringArm = Seq (Call [2%nat] "intern_nstr" stringArgs) stringTail.
Proof. reflexivity. Qed.

Definition advancedHeap input pins := set64 (copiedEq input pins) (tier0 1) (W 0) (W 2).
Definition advancedLocals input pins loc :=
  setLoc (State (advancedHeap input pins) loc) 5 (W 0).
Local Opaque afterCopy stringTail.

Lemma control_room input pins :
  Z.of_nat (List.length (words (copiedEq input pins) (tier0 1))) = 256.
Proof.
  unfold copiedEq, copiedE, nanonPushed. rewrite !size_set64.
  exact (proj1 (old_sizes input pins)).
Qed.

Local Opaque copiedEq.
Definition CommitSource input pins :=
  forall p k (loc : nat -> word), loc 2%nat = W 0 -> loc 4%nat = W 2 ->
    loc 7%nat = W 2 -> loc 8%nat = W 0 ->
    step p k afterCopy (State (copiedEq input pins) loc) =
      Ok (Normal,advancedLocals input pins loc) /\
    evalArgs stringArgs (advancedLocals input pins loc) = Ok [W 0; W 0; W 2].

Theorem generated_commit input pins : CommitSource input pins.
Proof.
  intros p k loc Parent Size Count Cursor. split.
  - rewrite generated_cursor_shape.
    cbn [step evalE bind heap locals]. rewrite Cursor, Count.
    unfold bound. rewrite control_room.
    change (U (W 0) <? 256) with true. cbn [bind setHeap locals].
    rewrite Cursor. reflexivity.
  - change (Ok [loc 2%nat; W 0; loc 4%nat] = Ok [W 0; W 0; W 2]).
    rewrite Parent, Size. reflexivity.
Qed.
End X64RomCommitSource.
