(** Simultaneously keep all five complete physical level constructor
    tables. Their witnesses are independent. No denotation or typing
    assumption on the data is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLPendingTempSuccBounds AguaLPendingTempIMaxBounds AguaLPendingTempParamBounds
  AguaLPendingTempListPiMax AguaLPendingTempListPiStore AguaLPendingLevelLeaves
  AguaLPendingLevelZero AguaLPendingLevelSucc AguaLPendingLevelMax AguaLPendingLevelIMax
  AguaLPendingLevelParam AguaLPendingWorkerInternerFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLPendingTempListPiStore AguaLPendingLevelLeaves.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiTables.
Definition Live m := forall f, Before f m.
Definition spec f := match f with
  | Zero => AguaLPendingLevelZero.rules
  | Succ => AguaLPendingLevelSucc.rules
  | Max => AguaLPendingLevelMax.rules
  | IMax => AguaLPendingLevelIMax.rules
  | Param => AguaLPendingLevelParam.rules
  end.
Definition family f := target (spec f).
Definition families := [Zero;Succ;Max;IMax;Param].
Lemma member f : In f families.
Proof. destruct f;cbn [families In];auto 8. Qed.
Lemma level f : constructorKind (family f) = LevelKind.
Proof. destruct f;reflexivity. Qed.
Lemma name f : root (spec f) = AguaLPendingWorkerInternerFrame.intern (family f).
Proof. destruct f;reflexivity. Qed.
Lemma legal f : AguaLPendingWorkerInternerFrame.valid (family f) = true.
Proof. destruct f;reflexivity. Qed.
Lemma framed f m t :
  Still (spec f) m t -> Before f m -> Before f t.
Proof.
  intros [Frame Col]. destruct f;intros (on & p & q & Source);exists on,p,q.
  - exact (read_framed_nullary_store _ _ _ _ _ _ _ _ _ Frame Source).
  - exact (read_framed_word_column _ _ _ _ _ _ _ _ _ _ _ _ Frame Col Source).
  - exact (read_framed_packed_column _ _ _ _ _ _ _ _ _ _ _ _ Frame Col Source).
  - exact (read_framed_packed_column _ _ _ _ _ _ _ _ _ _ _ _ Frame Col Source).
  - exact (read_framed_word_store _ _ _ _ _ _ _ _ _ Frame Source).
Qed.
End AguaLPendingTempListPiTables.
Print Assumptions AguaLPendingTempListPiTables.level AguaLPendingTempListPiTables.framed.
