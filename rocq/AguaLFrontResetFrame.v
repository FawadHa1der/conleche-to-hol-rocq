(** Physical framing of reset: only the nine frontend control cells change.
    Dense records, sparse slots, graph nodes and declaration rows are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaMemoLayout AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation
 AguaLArenaMemoClearCode AguaLArenaMemoClearFrame AguaLFrontIdSparseRelation AguaLFrontResetCode AguaLFrontResetTable.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaWriteRecord
 AguaLArenaMemoLayout AguaLArenaProtectedMemos AguaLArenaMemoFrameRelation
 AguaLArenaMemoClearCode AguaLArenaMemoClearFrame AguaLFrontIdSparseRelation AguaLFrontResetCode AguaLFrontResetTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontResetFrame.
Local Opaque U W add set64.
Lemma reset_prefix_size m a:List.length(words(frontResetPrefix m)a)=List.length(words m a).
Proof. unfold frontResetPrefix;rewrite !size_set64;reflexivity. Qed.
Lemma reset_prefix_arrays m a:a<>tier0 1->words(frontResetPrefix m)a=words m a.
Proof. intro Other;unfold frontResetPrefix;rewrite !words_set64_other by exact Other;reflexivity. Qed.
Lemma reset_prefix_control m i:W 70<>i->W 71<>i->W 72<>i->
 readWord(frontResetPrefix m)(tier0 1)i=readWord m(tier0 1)i.
Proof. intros A B C;unfold frontResetPrefix;rewrite !read_word_set64_index by assumption;reflexivity. Qed.
Lemma reset_prefix_memo schema m:memoArray schema<>1%nat->
 W 70<>memoControl schema->W 71<>memoControl schema->W 72<>memoControl schema->
 MemoFrame schema m(frontResetPrefix m).
Proof.
 intros Array A B C;split.
 - apply reset_prefix_arrays;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence.
 - split;[apply reset_prefix_control;assumption|apply reset_prefix_size].
Qed.
Lemma clear_other_memo schema other m:memoArray other<>1%nat->
 memoControl schema<>memoControl other->add(memoControl schema)(W 1)<>memoControl other->
 MemoFrame other m(memoClearMemory schema m).
Proof.
 intros Array First Second;split.
 - apply memo_clear_arrays;intro Same;apply(f_equal arr)in Same;cbn[arr tier0]in Same;congruence.
 - split;[apply memo_clear_other_control;assumption|apply memo_clear_size].
Qed.
Lemma clear_sparse_preserve schema other m table:memoArray other<>1%nat->
 memoControl schema<>memoControl other->add(memoControl schema)(W 1)<>memoControl other->
 FrontSparseRelation other m table->FrontSparseRelation other(memoClearMemory schema m)table.
Proof.
 intros Array First Second Relation;eapply memo_frame_relation;
 [apply clear_other_memo;assumption|intros w v Value;exact Value|exact Relation].
Qed.
Lemma reset_size m a:List.length(words(frontResetMemory m)a)=List.length(words m a).
Proof. unfold frontResetMemory,frontResetLevels,frontResetNames;rewrite !memo_clear_size,reset_prefix_size;reflexivity. Qed.
Lemma reset_arrays m a:a<>tier0 1->words(frontResetMemory m)a=words m a.
Proof. intro Other;unfold frontResetMemory,frontResetLevels,frontResetNames;rewrite !memo_clear_arrays,reset_prefix_arrays by exact Other;reflexivity. Qed.
Lemma reset_bytes m:bytes(frontResetMemory m)=bytes m.
Proof. reflexivity. Qed.
Lemma reset_globals m:globals(frontResetMemory m)=globals m.
Proof. reflexivity. Qed.
Definition ResetControl i:=In i[W 64;W 65;W 66;W 67;W 68;W 69;W 70;W 71;W 72].
Lemma reset_other_control m i:~ResetControl i->readWord(frontResetMemory m)(tier0 1)i=readWord m(tier0 1)i.
Proof.
 intro Outside;unfold frontResetMemory,frontResetLevels,frontResetNames.
 rewrite !memo_clear_other_control;cbn[memoControl];
 try(replace(add(W 64)(W 1))with(W 65)by reflexivity);
 try(replace(add(W 66)(W 1))with(W 67)by reflexivity);
 try(replace(add(W 68)(W 1))with(W 69)by reflexivity).
 all:first[apply reset_prefix_control;intro Same;apply Outside;unfold ResetControl;subst i;simpl;auto 12
 |intro Same;apply Outside;unfold ResetControl;subst i;simpl;auto 12].
Qed.
End AguaLFrontResetFrame.
Print Assumptions AguaLFrontResetFrame.reset_other_control.
