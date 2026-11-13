(** Read-based frame for the complete dense-plus-sparse frontend ID table.
    This is discharged separately for arena constructor writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLArenaMemoFrameRelation AguaLFrontDense AguaLFrontIdSparseRelation AguaLFrontTableRelation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLArenaMemoFrameRelation AguaLFrontDense AguaLFrontIdSparseRelation AguaLFrontTableRelation.
Unset Implicit Arguments.
Module AguaLFrontTableFrame.
Record FrontTableFrame array counter schema before after : Prop := {
  table_frame_dense : words after (tier0 array)=words before (tier0 array);
  table_frame_counter : readWord after (tier0 1) counter=readWord before (tier0 1) counter;
  table_frame_memo : MemoFrame schema before after
}.
Theorem front_table_frame_refl array counter schema m : FrontTableFrame array counter schema m m.
Proof. constructor;[reflexivity|reflexivity|repeat split;reflexivity]. Qed.
Theorem front_table_frame_trans array counter schema a b c :
  FrontTableFrame array counter schema a b -> FrontTableFrame array counter schema b c ->
  FrontTableFrame array counter schema a c.
Proof.
  intros [Dense Counter [Memo [Stamp Size]]] [Dense' Counter' [Memo' [Stamp' Size']]].
  constructor;[rewrite Dense',Dense;reflexivity|rewrite Counter',Counter;reflexivity|].
  split;[rewrite Memo',Memo;reflexivity|split;[rewrite Stamp',Stamp;reflexivity|rewrite Size',Size;reflexivity]].
Qed.
Theorem front_table_frame_relation array counter schema before after table :
  FrontTableFrame array counter schema before after ->
  FrontTableRelation array counter schema before table -> FrontTableRelation array counter schema after table.
Proof.
  intros [DenseFrame CounterFrame MemoFrame] [Size Control Prefix Dense [sparse [Sparse Agreement]]].
  assert (Read:forall i,frontDenseRead after array i=frontDenseRead before array i).
  { intro i;unfold frontDenseRead,readWord;rewrite DenseFrame;reflexivity. }
  constructor.
  - rewrite DenseFrame;exact Size.
  - rewrite (proj2 (proj2 MemoFrame));exact Control.
  - rewrite CounterFrame,DenseFrame;exact Prefix.
  - intros i Inside;rewrite CounterFrame in Inside;rewrite Read;exact (Dense i Inside).
  - exists sparse;split.
    + eapply memo_frame_relation;[exact MemoFrame|intros w v Value;exact Value|exact Sparse].
    + intros i Outside;rewrite CounterFrame in Outside;exact (Agreement i Outside).
Qed.
Print Assumptions front_table_frame_relation.
End AguaLFrontTableFrame.
