(** The rich source validator rejects exactly the metadata accepted by the
    pinned word validator's overflowing constructor sum. The actual parser rejects this twenty-digit input before validation.
    This is not a whole-file acceptance discrepancy. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words Syntax ScanTypes ExportC.
Import ListNotations X64Words Syntax ScanTypes ExportC.
Module AguaLFrontInductiveValidationOverflowSource.
Open Scope nat_scope.
Definition sourceOverflowName n:ExportC.Result Name:=inr(if Nat.eqb n 0 then NAnon else NNum NAnon n).
Definition sourceOverflowLookup:=ExportC.mkLk sourceOverflowName(fun _=>inr LZero)(fun _=>inr(ESort LZero)).
Definition sourceOverflowType params:=mkIndTypeRec(mkCVRec 0[]0)[1;2]false false false 0 0 params.
Definition sourceOverflowCtor params name:=mkIndCtorRec(mkCVRec name[]0)false 1 params None None.
Theorem source_validation_rejects params:
 ExportC.validateInd sourceOverflowLookup[sourceOverflowType params]
 [sourceOverflowCtor params 1;sourceOverflowCtor params 2][]=
 inl(Invalid(ConstructorFields(NNum NAnon 1)1 params 0)).
Proof.
 unfold ExportC.validateInd.
 cbn[sourceOverflowType sourceOverflowCtor typeIsUnsafe typeNumParams typeCV typeCtors sourceOverflowLookup sourceOverflowName
 ExportC.name ExportC.expr ExportC.mapM ExportC.bind cvName cvType List.existsb List.map List.hd List.forallb].
 rewrite Nat.eqb_refl.
 cbn[ExportC.mapM ExportC.bind ExportC.name ExportC.expr sourceOverflowLookup sourceOverflowName
 sourceOverflowType sourceOverflowCtor typeCV typeCtors ctorCV cvName cvType List.concat List.app List.length].
 cbn[orb andb negb Nat.eqb Name_nodup Name_mem Name_eqb ExportC.orderCtors ExportC.orderTypeCtors
 ExportC.findLastCtor ExportC.bind sourceOverflowCtor ctorCidx ctorInduct ctorCV cvType
 sourceOverflowLookup ExportC.expr ExportC.indPiTeleLen ctorNumFields].
 assert(Fields:(params+1=?0)=false)by(apply Nat.eqb_neq;lia).
 rewrite Fields;reflexivity.
Qed.
Definition overflowParams:nat:=Z.to_nat(wordModulus-1).
Corollary exact_source_validation_rejects:
 ExportC.validateInd sourceOverflowLookup[sourceOverflowType overflowParams]
 [sourceOverflowCtor overflowParams 1;sourceOverflowCtor overflowParams 2][]=
 inl(Invalid(ConstructorFields(NNum NAnon 1)1 overflowParams 0)).
Proof. apply source_validation_rejects. Qed.
Corollary exact_source_declaration_rejects:
 ExportC.declOf sourceOverflowLookup(DRInd[sourceOverflowType overflowParams]
 [sourceOverflowCtor overflowParams 1;sourceOverflowCtor overflowParams 2][])=
 inl(Invalid(ConstructorFields(NNum NAnon 1)1 overflowParams 0)).
Proof. unfold ExportC.declOf;rewrite exact_source_validation_rejects;reflexivity. Qed.
End AguaLFrontInductiveValidationOverflowSource.
Print Assumptions AguaLFrontInductiveValidationOverflowSource.exact_source_declaration_rejects.
