(** Successful intermediate updates refine the complete ExportC operations.
    String decoding is required only for expression literals; name components
    and universe parameters are preserved byte-for-byte. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes ScanStringValidity ExportC AguaLFrontSourceNameLevelLines
 AguaLFrontUtf8Syntax AguaLFrontUtf8State AguaLFrontRawExpression AguaLFrontRichLine AguaLFrontRichExpression.
Import ListNotations ScanTypes AguaLFrontSourceNameLevelLines AguaLFrontUtf8Syntax AguaLFrontUtf8State
 AguaLFrontRawExpression AguaLFrontRichLine AguaLFrontRichExpression.
Unset Implicit Arguments.
Module AguaLFrontRichApply.
Theorem rich_expression_apply raw rich i record after:
 Utf8State raw rich->ScanStringValidity.expression record->Frontend.applyLine raw(rawExprLine i record)=inr after->
 exists final,ExportC.applyLine rich(LRExpr i record)=inr final /\Utf8State after final.
Proof.
 intros Related Valid Applied;destruct(raw_expression_application raw i record after Applied)as[Fresh[value[Read Same]]];subst after.
 destruct(raw_expression_rich raw rich record value Related Valid Read)as[decoded[Built Decode]].
 exists(mkStateD(st_names rich)(st_levels rich)((i,decoded)::st_exprs rich)(st_decls rich));split.
 - cbn[ExportC.applyLine];unfold ExportC.fresh;rewrite <-(utf8_table_bound _ _(utf8_exprs _ _ Related)i),Fresh;cbn[ExportC.bind];rewrite Built;reflexivity.
 - destruct Related as[Names Levels Exprs Decls];constructor;cbn[st_names st_levels st_exprs st_decls];try assumption.
   apply utf8_table_cons;assumption.
Qed.
Theorem rich_name_apply raw rich i record after:
 Utf8State raw rich->Frontend.applyLine raw(sourceNameLine i record)=inr after->
 exists final,ExportC.applyLine rich(LRName i record)=inr final /\Utf8State after final.
Proof.
 intros[Names Levels Exprs Decls]Run;destruct record;cbn[sourceNameLine Frontend.applyLine]in Run;
 destruct(table_bound(st_names raw)i)eqn:Fresh;try discriminate.
 all:repeat match type of Run with context[match ?x with Some _=>_ |None=>_ end]=>destruct x eqn:?;cbn in Run;try discriminate end.
 all:injection Run as Same;subst after;eexists;split.
 all:try(cbv beta iota zeta delta[ExportC.applyLine ExportC.nameOf ExportC.stateLk ExportC.name ExportC.lookup ExportC.fresh];rewrite <-Names;
 repeat match goal with H:?x=Some _|-context[?x]=>rewrite H end;rewrite Fresh;reflexivity).
 all:constructor;cbn[st_names st_levels st_exprs st_decls];first[reflexivity|assumption].
Qed.
Theorem rich_level_apply raw rich i record after:
 Utf8State raw rich->Frontend.applyLine raw(sourceLevelLine i record)=inr after->
 exists final,ExportC.applyLine rich(LRLevel i record)=inr final /\Utf8State after final.
Proof.
 intros[Names Levels Exprs Decls]Run;destruct record;cbn[sourceLevelLine Frontend.applyLine]in Run;
 destruct(table_bound(st_levels raw)i)eqn:Fresh;try discriminate.
 all:repeat match type of Run with context[match ?x with Some _=>_ |None=>_ end]=>destruct x eqn:?;cbn in Run;try discriminate end.
 all:injection Run as Same;subst after;eexists;split.
 all:try(cbv beta iota zeta delta[ExportC.applyLine ExportC.levelOf ExportC.stateLk ExportC.name ExportC.level ExportC.lookup ExportC.fresh];
 try rewrite <-Names;rewrite <-Levels;rewrite Fresh;
 repeat match goal with H:?x=Some _|-context[?x]=>rewrite H end;reflexivity).
 all:constructor;cbn[st_names st_levels st_exprs st_decls];first[reflexivity|assumption].
Qed.
End AguaLFrontRichApply.
Print Assumptions AguaLFrontRichApply.rich_expression_apply.
Print Assumptions AguaLFrontRichApply.rich_name_apply.
Print Assumptions AguaLFrontRichApply.rich_level_apply.
