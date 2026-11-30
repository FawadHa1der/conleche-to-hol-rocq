(** A recursive installation iteration changes only its remaining pointer
    table suffix, while appending records and preserving every earlier cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecordValue AguaLWordStoreFrame
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallRange.
Record InstallRangeFrame m final base capacity(start:nat):Prop:={
 install_range_owned:PermanentOwned final base capacity;
 install_range_growth:U(readWord m(tier0 68)(W 0))<=U(readWord final(tier0 68)(W 0));
 install_range_words:WordStoreFrame[68]%nat m final;
 install_range_prefix:forall index,0<U index<=U(readWord m(tier0 68)(W 0))->
 (U index<U base+Z.of_nat start\/U base+U capacity<=U index)->
 readWord final(tier0 68)index=readWord m(tier0 68)index
}.
Local Opaque U W add.
Theorem install_range_refl m base capacity start:
 PermanentOwned m base capacity->InstallRangeFrame m m base capacity start.
Proof. intro Owned;constructor;[exact Owned|lia|apply word_store_refl|intros;reflexivity]. Qed.
Theorem install_range_trans m middle final base capacity start:
 InstallRangeFrame m middle base capacity start->InstallRangeFrame middle final base capacity start->InstallRangeFrame m final base capacity start.
Proof.
 intros Before After;constructor.
 - exact(install_range_owned _ _ _ _ _ After).
 - pose proof(install_range_growth _ _ _ _ _ Before);pose proof(install_range_growth _ _ _ _ _ After);lia.
 - eapply word_store_trans;[exact(install_range_words _ _ _ _ _ Before)|exact(install_range_words _ _ _ _ _ After)].
 - intros index Bound Outside;rewrite(install_range_prefix _ _ _ _ _ After index);[exact(install_range_prefix _ _ _ _ _ Before index Bound Outside)| |exact Outside].
   pose proof(install_range_growth _ _ _ _ _ Before);lia.
Qed.
Theorem install_range_weaken m final base capacity earlier later:
 (earlier<=later)%nat->InstallRangeFrame m final base capacity later->InstallRangeFrame m final base capacity earlier.
Proof.
 intros Order Frame;constructor;[exact(install_range_owned _ _ _ _ _ Frame)|exact(install_range_growth _ _ _ _ _ Frame)|exact(install_range_words _ _ _ _ _ Frame)|].
 intros index Bound Outside;apply(install_range_prefix _ _ _ _ _ Frame index Bound);destruct Outside;[left|right];lia.
Qed.
Theorem install_range_extension m final base capacity start:
 InstallRangeFrame m final base capacity start->PermanentExtension m final base capacity.
Proof.
 intro Frame;constructor;[exact(install_range_owned _ _ _ _ _ Frame)|exact(install_range_growth _ _ _ _ _ Frame)|exact(install_range_words _ _ _ _ _ Frame)|].
 intros index Bound Outside;apply(install_range_prefix _ _ _ _ _ Frame index Bound);destruct Outside;[left|right];lia.
Qed.
Theorem install_range_appended m final base capacity start:
 PermanentOwned m base capacity->PermanentAppended m final->InstallRangeFrame m final base capacity start.
Proof.
 intros Owned Appended;constructor.
 - exact(permanent_appended_owned _ _ _ _ Appended Owned).
 - exact(permanent_appended_growth _ _ Appended).
 - exact(permanent_appended_frame _ _ Appended).
 - intros index Bound Outside;exact(permanent_appended_prefix _ _ Appended index Bound).
Qed.
Theorem install_range_write m base capacity index value:
 PermanentOwned m base capacity->Z.of_nat index<U capacity->
 let final:=set64 m(tier0 68)(add base(W(Z.of_nat index)))value in
 InstallRangeFrame m final base capacity index/\readWord final(tier0 68)(add base(W(Z.of_nat index)))=value.
Proof.
 intros Owned Index final.
 assert(IndexWord:U(W(Z.of_nat index))=Z.of_nat index).
 { rewrite U_W,Z.mod_small;[reflexivity|pose proof(U_range capacity);lia]. }
 assert(Offset:U(W(Z.of_nat index))<U capacity)by(rewrite IndexWord;exact Index).
 destruct(permanent_field_preserved m base capacity(W(Z.of_nat index))value Owned Offset)as[Preserved[Value Others]].
 split;[constructor|exact Value].
 - exact(permanent_preserved_owned _ _ _ _ Preserved).
 - unfold final;rewrite(permanent_preserved_header _ _ _ _ Preserved);lia.
 - exact(permanent_preserved_frame _ _ _ _ Preserved).
 - intros location Bound Outside;unfold final;apply read_word_set64_index;intro Same;apply(f_equal U)in Same.
   rewrite(proj1(work_block_address m 68 base capacity(W(Z.of_nat index))(proj1 Owned)(proj2 Owned)Offset)),IndexWord in Same.
   destruct Owned as[Ready[Positive Span]];destruct Outside;lia.
Qed.
End AguaLFrontInductiveInstallRange.
Print Assumptions AguaLFrontInductiveInstallRange.install_range_write.
