(** The constant-value bridge keeps byte names and universe parameters exact,
    and interprets all nested literal strings in the stored type. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontUtf8Syntax
 AguaLFrontUtf8Declarations AguaLFrontUtf8State AguaLFrontRichExpression.
Import ListNotations ScanTypes AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State AguaLFrontRichExpression.
Unset Implicit Arguments.
Module AguaLFrontRichConstant.
Theorem rich_constant_value raw rich record name params ty:
 Utf8State raw rich->table_get(st_names raw)(cvName record)=Some name->
 table_get(st_exprs raw)(cvType record)=Some ty->
 table_get_list(st_names raw)(cvLevelParams record)=Some params->
 exists decoded,ExportC.cvOf(ExportC.stateLk rich)record=inr decoded /\
 decodeConstant(mkConstantVal name params ty)=Some decoded.
Proof.
 intros[Names Levels Exprs Decls]Name TyRead Params.
 destruct(utf8_table_get _ _ Exprs(cvType record)ty TyRead)as[ty'[RichType Decode]].
 exists(mkConstantVal name params ty');split.
 - cbv beta iota zeta delta[ExportC.cvOf ExportC.stateLk ExportC.name ExportC.expr ExportC.lookup].
   rewrite <-Names,Name;cbn[ExportC.bind];rewrite RichType;cbn[ExportC.bind].
   change(ExportC.bind(ExportC.mapM(ExportC.lookup ExportC.Names(st_names raw))(cvLevelParams record))
     (fun values=>inr(mkConstantVal name values ty'))=inr(mkConstantVal name params ty')).
   rewrite(export_lookup_list ExportC.Names(st_names raw)(cvLevelParams record)params Params);reflexivity.
 - unfold decodeConstant;cbn[cv_type cv_name cv_lparams];rewrite Decode;reflexivity.
Qed.
End AguaLFrontRichConstant.
Print Assumptions AguaLFrontRichConstant.rich_constant_value.
