(** Successful byte-valued reconstruction interprets to the complete rich
    ExportC expression builder, including nested Unicode string literals. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes Scan ScanStringValidity ExportC
 AguaLFrontUtf8Syntax AguaLFrontUtf8State AguaLFrontRawExpression.
Import ListNotations ScanTypes AguaLFrontUtf8Syntax AguaLFrontUtf8State AguaLFrontRawExpression.
Unset Implicit Arguments.
Module AguaLFrontRichExpression.
Lemma export_lookup_list{A}kind(tab:list(nat*A))indices values:
 table_get_list tab indices=Some values->ExportC.mapM(ExportC.lookup kind tab)indices=inr values.
Proof.
 revert values;induction indices as[|i rest IH];intros values Read;[injection Read as Same;subst;reflexivity|].
 cbn[table_get_list]in Read;destruct(table_get tab i)as[value|]eqn:Head;[|discriminate].
 destruct(table_get_list tab rest)as[tail|]eqn:Tail;[|discriminate];injection Read as Same;subst values.
 assert(HeadRich:ExportC.lookup kind tab i=inr value)by(unfold ExportC.lookup;rewrite Head;reflexivity).
 change(ExportC.bind(ExportC.lookup kind tab i)(fun value=>ExportC.bind(ExportC.mapM(ExportC.lookup kind tab)rest)(fun tail=>inr(value::tail)))=inr(value::tail)).
 rewrite HeadRich;change(ExportC.bind(ExportC.mapM(ExportC.lookup kind tab)rest)(fun xs=>inr(value::xs))=inr(value::tail)).
 rewrite(IH tail eq_refl);reflexivity.
Qed.
Theorem raw_expression_rich raw rich record value:
 Utf8State raw rich->ScanStringValidity.expression record->rawExprOf raw record=Some value->
 exists decoded,ExportC.exprOf(ExportC.stateLk rich)record=inr decoded /\decodeExpr value=Some decoded.
Proof.
 intros[Names Levels Exprs Decls]Valid Read;destruct record as[k|u|n us|f a|t b|t b|t v b|n j s|n|bytes];cbn[rawExprOf]in Read.
 - injection Read as Same;subst value;exists(EBVar k);split;reflexivity.
 - destruct(table_get(st_levels raw)u)as[level|]eqn:Level;[|discriminate].
   injection Read as Same;subst value;exists(ESort level);split;[|reflexivity].
   cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.level ExportC.lookup];rewrite <-Levels,Level;reflexivity.
 - destruct(table_get(st_names raw)n)as[name|]eqn:Name;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get_list(st_levels raw)us)as[levels|]eqn:List;[|discriminate].
   injection Read as Same;subst value;exists(EConst name levels);split;[|reflexivity].
   cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.name ExportC.level ExportC.lookup];rewrite <-Names,Name;cbn[ExportC.bind].
   change(ExportC.bind(ExportC.mapM(ExportC.lookup ExportC.Levels(st_levels rich))us)(fun values=>inr(EConst name values))=inr(EConst name levels)).
   rewrite <-Levels,(export_lookup_list ExportC.Levels(st_levels raw)us levels List);reflexivity.
 - destruct(table_get(st_exprs raw)f)as[fn|]eqn:F;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get(st_exprs raw)a)as[arg|]eqn:A;[|discriminate].
   injection Read as Same;subst value.
   destruct(utf8_table_get _ _ Exprs f fn F)as[fn'[F' DF]];destruct(utf8_table_get _ _ Exprs a arg A)as[arg'[A' DA]].
   exists(EApp fn' arg');split.
   + cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.expr ExportC.lookup];rewrite F';cbn[ExportC.bind];rewrite A';reflexivity.
   + cbn[decodeExpr];rewrite DF;cbn[optionBind];rewrite DA;reflexivity.
 - destruct(table_get(st_exprs raw)t)as[ty|]eqn:T;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get(st_exprs raw)b)as[body|]eqn:B;[|discriminate].
   injection Read as Same;subst value.
   destruct(utf8_table_get _ _ Exprs t ty T)as[ty'[T' DT]];destruct(utf8_table_get _ _ Exprs b body B)as[body'[B' DB]].
   exists(ELam ty' body');split.
   + cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.expr ExportC.lookup];rewrite T';cbn[ExportC.bind];rewrite B';reflexivity.
   + cbn[decodeExpr];rewrite DT;cbn[optionBind];rewrite DB;reflexivity.
 - destruct(table_get(st_exprs raw)t)as[ty|]eqn:T;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get(st_exprs raw)b)as[body|]eqn:B;[|discriminate].
   injection Read as Same;subst value.
   destruct(utf8_table_get _ _ Exprs t ty T)as[ty'[T' DT]];destruct(utf8_table_get _ _ Exprs b body B)as[body'[B' DB]].
   exists(EForall ty' body');split.
   + cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.expr ExportC.lookup];rewrite T';cbn[ExportC.bind];rewrite B';reflexivity.
   + cbn[decodeExpr];rewrite DT;cbn[optionBind];rewrite DB;reflexivity.
 - destruct(table_get(st_exprs raw)t)as[ty|]eqn:T;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get(st_exprs raw)v)as[val|]eqn:V;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get(st_exprs raw)b)as[body|]eqn:B;[|discriminate].
   injection Read as Same;subst value.
   destruct(utf8_table_get _ _ Exprs t ty T)as[ty'[T' DT]];destruct(utf8_table_get _ _ Exprs v val V)as[val'[V' DV]];
   destruct(utf8_table_get _ _ Exprs b body B)as[body'[B' DB]].
   exists(ELet ty' val' body');split.
   + cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.expr ExportC.lookup];rewrite T';cbn[ExportC.bind];rewrite V';cbn[ExportC.bind];rewrite B';reflexivity.
   + cbn[decodeExpr];rewrite DT;cbn[optionBind];rewrite DV;cbn[optionBind];rewrite DB;reflexivity.
 - destruct(table_get(st_names raw)n)as[name|]eqn:N;cbn[optionBind]in Read;[|discriminate].
   destruct(table_get(st_exprs raw)s)as[struct|]eqn:S;[|discriminate].
   injection Read as Same;subst value;destruct(utf8_table_get _ _ Exprs s struct S)as[struct'[S' DS]].
   exists(EProj name j struct');split.
   + cbv beta iota zeta delta[ExportC.exprOf ExportC.stateLk ExportC.name ExportC.expr ExportC.lookup];rewrite <-Names,N;cbn[ExportC.bind];rewrite S';reflexivity.
   + cbn[decodeExpr];rewrite DS;reflexivity.
 - injection Read as Same;subst value;exists(ELit(LitNat n));split;reflexivity.
 - injection Read as Same;subst value;change(Scan.validUTF8 bytes=true)in Valid;unfold Scan.validUTF8 in Valid.
   destruct(Scan.decodeUTF8 bytes)as[chars|]eqn:Decoded;[|discriminate].
   exists(ELit(LitStr chars));split;[cbn[ExportC.exprOf];rewrite Decoded;reflexivity|apply decode_expr_string;exact Decoded].
Qed.
End AguaLFrontRichExpression.
Print Assumptions AguaLFrontRichExpression.raw_expression_rich.
