(** The pointer table occupies an earlier permanent range. Installation may
    extend the arena and update that range while preserving its exterior. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallExtension.
Local Opaque U W add.
Theorem permanent_extension_refl m q size:PermanentOwned m q size->PermanentExtension m m q size.
Proof. intro Owned;constructor;[exact Owned|lia|apply word_store_refl|intros;reflexivity]. Qed.
Theorem permanent_extension_trans m middle final q size:
 PermanentExtension m middle q size->PermanentExtension middle final q size->PermanentExtension m final q size.
Proof.
 intros Before After;constructor.
 - exact(permanent_extended_owned _ _ _ _ After).
 - pose proof(permanent_extended_growth _ _ _ _ Before);pose proof(permanent_extended_growth _ _ _ _ After);lia.
 - eapply word_store_trans;[exact(permanent_extended_frame _ _ _ _ Before)|exact(permanent_extended_frame _ _ _ _ After)].
 - intros index Bound Outside;rewrite(permanent_extended_prefix _ _ _ _ After index);[exact(permanent_extended_prefix _ _ _ _ Before index Bound Outside)| |exact Outside].
   pose proof(permanent_extended_growth _ _ _ _ Before);lia.
Qed.
Theorem permanent_appended_extension m final q size:
 PermanentOwned m q size->PermanentAppended m final->PermanentExtension m final q size.
Proof.
 intros Owned Appended;constructor.
 - exact(permanent_appended_owned _ _ _ _ Appended Owned).
 - exact(permanent_appended_growth _ _ Appended).
 - exact(permanent_appended_frame _ _ Appended).
 - intros index Bound Outside;exact(permanent_appended_prefix _ _ Appended index Bound).
Qed.
Theorem permanent_preserved_extension m final q size:
 PermanentPreserved m final q size->PermanentExtension m final q size.
Proof.
 intro Preserved;constructor.
 - exact(permanent_preserved_owned _ _ _ _ Preserved).
 - rewrite(permanent_preserved_header _ _ _ _ Preserved);lia.
 - exact(permanent_preserved_frame _ _ _ _ Preserved).
 - intros index Bound Outside;exact(permanent_preserved_outside _ _ _ _ Preserved index Outside).
Qed.
Theorem permanent_extension_write m q size offset value:
 PermanentOwned m q size->U offset<U size->
 PermanentExtension m(set64 m(tier0 68)(add q offset)value)q size/\
 readWord(set64 m(tier0 68)(add q offset)value)(tier0 68)(add q offset)=value.
Proof.
 intros Owned Offset;destruct(permanent_field_preserved m q size offset value Owned Offset)as[Preserved[Value Others]].
 split;[apply permanent_preserved_extension;exact Preserved|exact Value].
Qed.
Theorem permanent_extension_widen m final base size q width:
 PermanentOwned m base size->PermanentExtension m final q width->
 U base<=U q->U q+U width<=U base+U size->PermanentExtension m final base size.
Proof.
 intros Owned Extension Start End;constructor.
 - eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
 - exact(permanent_extended_growth _ _ _ _ Extension).
 - exact(permanent_extended_frame _ _ _ _ Extension).
 - intros index Bound Outside;apply(permanent_extended_prefix _ _ _ _ Extension index Bound);destruct Outside;[left|right];lia.
Qed.
End AguaLFrontInductiveInstallExtension.
Print Assumptions AguaLFrontInductiveInstallExtension.permanent_extension_widen.
