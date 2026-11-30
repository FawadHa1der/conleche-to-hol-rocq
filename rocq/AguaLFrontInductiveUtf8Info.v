(** Every reconstructed inductive constant and complete rule list has the
    corresponding raw declaration payload. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
 AguaLFrontInductiveUtf8Lookup AguaLFrontInductiveUtf8Reconstruct AguaLFrontInductiveInstallSource.
Import ListNotations ScanTypes AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontInductiveUtf8Lookup
 AguaLFrontInductiveUtf8Reconstruct AguaLFrontInductiveInstallSource.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Info.
Section Related.
Variables left right:ExportC.Lk.
Hypothesis Names:forall i,ExportC.name left i=ExportC.name right i.
Hypothesis Exprs:forall i,ResultShape(fun a b=>decodeExpr a=Some b)(ExportC.expr left i)(ExportC.expr right i).
Theorem type_info_decodes record:
 ResultShape(fun a b=>decodeInfo a=Some b)(typeInfoOf left record)(typeInfoOf right record).
Proof.
 unfold typeInfoOf;eapply result_bind_shape;[exact(constant_decodes left right Names Exprs(typeCV record))|].
 intros cv decoded Decode;cbn[ResultShape decodeInfo];rewrite Decode;reflexivity.
Qed.
Theorem ctor_info_decodes record:
 ResultShape(fun a b=>decodeInfo a=Some b)(ctorInfoOf left record)(ctorInfoOf right record).
Proof.
 unfold ctorInfoOf;eapply result_bind_shape;[exact(constant_decodes left right Names Exprs(ctorCV record))|].
 intros cv decoded Decode;cbn[ResultShape decodeInfo];rewrite Decode;reflexivity.
Qed.
Theorem rec_info_decodes record:
 ResultShape(fun a b=>decodeInfo a=Some b)(recInfoOf left record)(recInfoOf right record).
Proof.
 unfold recInfoOf;eapply result_bind_shape.
 - exact(mapM_shapes _ _ (fun a b=>decodeRule a=Some b)(rule_decodes left right Names Exprs)(recRules record)).
 - intros rules decodedRules Rules;eapply result_bind_shape;[exact(constant_decodes left right Names Exprs(recCV record))|].
   intros cv decoded Decode;cbn[ResultShape decodeInfo];rewrite Decode;cbn[optionBind].
   rewrite(option_map_forall _ _ _ Rules);reflexivity.
Qed.
End Related.
End AguaLFrontInductiveUtf8Info.
Print Assumptions AguaLFrontInductiveUtf8Info.rec_info_decodes.
