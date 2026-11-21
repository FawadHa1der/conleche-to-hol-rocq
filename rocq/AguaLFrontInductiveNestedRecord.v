(** Scalar/source-pointer fields fit the same enclosing-record lifetime
    invariant as nested list fields, without growing either header. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNestedEnvironment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRuleVectorFrame
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNestedEnvironment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNestedRecord.
Local Opaque U W add.
Theorem nested_preserved_record m final parent size:
 RecordPreserved m final parent size->WorkReady m 71->NestedPreserved m final parent size.
Proof.
 intros[Owned Header Frame Outside]Lists.
 assert(Other:~In 71%nat[70%nat])by(cbn;intuition discriminate).
 constructor;[exact Owned|rewrite Header;lia| | | | |].
 - eapply work_ready_frame;[exact Frame|exact Other|exact Lists].
 - rewrite(work_read_frame _ _ _ 71(W 0)Frame Other);lia.
 - intros index Bound Out;apply Outside;exact Out.
 - intros index Bound;exact(work_read_frame _ _ _ 71 index Frame Other).
 - eapply word_store_widen;[|exact Frame];cbn;intuition.
Qed.
Theorem nested_preserved_refl m parent size:
 RecordOwned m parent size->WorkReady m 71->NestedPreserved m m parent size.
Proof. intros Owned Lists;apply nested_preserved_record;[apply record_preserved_refl;exact Owned|exact Lists]. Qed.
End AguaLFrontInductiveNestedRecord.
Print Assumptions AguaLFrontInductiveNestedRecord.nested_preserved_record.
