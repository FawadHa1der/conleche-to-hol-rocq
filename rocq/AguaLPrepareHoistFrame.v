(** The preparation prefix preserves the two existing hoist memo relations
    and the reserved-name vector, even when it extends the name graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation
 AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLRomNamesPins.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
 AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation AguaLHoistMemoRelation
 AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLRomNamesPins.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareHoistFrame.
Record Frame before after:Prop:={
 seen_memo:MemoFrame(MemoSchema 75(W 73))before after;
 name_memo:MemoFrame(MemoSchema 76(W 75))before after;
 name_pins:words after(tier0 128)=words before(tier0 128)
}.
Theorem refl m:Frame m m.
Proof. constructor;[repeat split|repeat split|];reflexivity. Qed.
Theorem trans before middle after:Frame before middle->Frame middle after->Frame before after.
Proof.
 intros [[A[B C]][D[E F]] G] [[H[I J]][K[L M]] N].
 constructor;[split;[rewrite H,A;reflexivity|split;[rewrite I,B;reflexivity|rewrite J,C;reflexivity]]|
 split;[rewrite K,D;reflexivity|split;[rewrite L,E;reflexivity|rewrite M,F;reflexivity]]|rewrite N,G;reflexivity].
Qed.
Theorem seen before after table:Frame before after->
 HoistSparseRelation(MemoSchema 75(W 73))before table->HoistSparseRelation(MemoSchema 75(W 73))after table.
Proof.
 intros Frame Relation;eapply(memo_frame_relation word word(MemoSchema 75(W 73))hoistWordCodec HoistWordValue before).
 - exact(seen_memo _ _ Frame).
 - intros w v Value;exact Value.
 - exact Relation.
Qed.
Theorem names before after table:Frame before after->
 HoistSparseRelation(MemoSchema 76(W 75))before table->HoistSparseRelation(MemoSchema 76(W 75))after table.
Proof.
 intros Frame Relation;eapply(memo_frame_relation word word(MemoSchema 76(W 75))hoistWordCodec HoistWordValue before).
 - exact(name_memo _ _ Frame).
 - intros w v Value;exact Value.
 - exact Relation.
Qed.
Theorem pins names names' levels levels' before after base values:
 Frame before after->NameLevelState names levels before->NameLevelState names' levels' after->
 NameViewsExtend names names'->NamesPinned before base values->NamesPinned after base values.
Proof.
 intros Frame Before After Views;revert base;induction values as[|value rest IH];intros base Pins;[exact I|].
 destruct Pins as[Head Tail];split.
 - exact(name_pins_read_frame names names' levels levels' before after Before After Views(name_pins _ _ Frame)base value Head).
 - exact(IH _ Tail).
Qed.
End AguaLPrepareHoistFrame.
Print Assumptions AguaLPrepareHoistFrame.seen.
Print Assumptions AguaLPrepareHoistFrame.names.
Print Assumptions AguaLPrepareHoistFrame.pins.
