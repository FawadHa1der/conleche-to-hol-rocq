(** A recursor object preserves its record arena and every old nested-list
    allocation while allowing its own nested rule list to extend array 71. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleVectorFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleVectorFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecEnvironment.
Record RecPreserved m final base:Prop:={
 rec_preserved_owned:RecordOwned final base(W 11);
 rec_preserved_header:readWord final(tier0 70)(W 0)=readWord m(tier0 70)(W 0);
 rec_preserved_outside:forall index,U index<U base\/U base+11<=U index->readWord final(tier0 70)index=readWord m(tier0 70)index;
 rec_preserved_lists:WorkReady final 71;
 rec_preserved_growth:U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0));
 rec_preserved_prefix:WorkPrefix m final 71(readWord m(tier0 71)(W 0));
 rec_preserved_frame:WordStoreFrame[70;71]%nat m final
}.
Local Opaque U W add.
Theorem rec_preserved_refl m base:RecordOwned m base(W 11)->WorkReady m 71->RecPreserved m m base.
Proof.
 intros Owned Lists;constructor;[exact Owned|reflexivity|intros;reflexivity|exact Lists|lia|intros index Bound;reflexivity|apply word_store_refl].
Qed.
Theorem rec_preserved_trans m middle final base:RecPreserved m middle base->RecPreserved middle final base->RecPreserved m final base.
Proof.
 intros[AOwned AHeader AOutside ALists AGrowth APrefix AFrame][BOwned BHeader BOutside BLists BGrowth BPrefix BFrame].
 constructor;[exact BOwned|rewrite BHeader;exact AHeader| |exact BLists|lia| |].
 - intros index Outside;rewrite BOutside,AOutside by exact Outside;reflexivity.
 - intros index Bound;rewrite BPrefix;[apply APrefix;exact Bound|lia].
 - eapply word_store_trans;[exact AFrame|exact BFrame].
Qed.
Theorem rec_preserved_record m final base:RecordPreserved m final base(W 11)->WorkReady m 71->RecPreserved m final base.
Proof.
 intros[Owned Header Frame Outside]Lists.
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 constructor;[exact Owned|exact Header|exact Outside| | | |].
 - eapply work_ready_frame;[exact Frame|exact Other|exact Lists].
 - rewrite(work_read_frame _ _ _ 71(W 0)Frame Other);lia.
 - intros index Bound;exact(work_read_frame _ _ _ 71 index Frame Other).
 - eapply word_store_widen;[|exact Frame];cbn;intuition.
Qed.
End AguaLFrontInductiveRecEnvironment.
Print Assumptions AguaLFrontInductiveRecEnvironment.rec_preserved_trans.
