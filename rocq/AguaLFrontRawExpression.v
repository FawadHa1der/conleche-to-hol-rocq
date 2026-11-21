(** Expose exactly the byte-valued intermediate expression reconstruction,
    including freshness and successful reference lookup, without weakening it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ScanTypes AguaLFrontRichLine AguaLFrontUtf8Syntax.
Import ListNotations ScanTypes AguaLFrontRichLine AguaLFrontUtf8Syntax.
Unset Implicit Arguments.
Module AguaLFrontRawExpression.
Definition rawExprOf st record:=match record with
|ERBvar n=>Some(EBVar n)
|ERSort u=>option_map ESort(table_get(st_levels st)u)
|ERConst n us=>optionBind(table_get(st_names st)n)(fun name=>option_map(EConst name)(table_get_list(st_levels st)us))
|ERApp f a=>optionBind(table_get(st_exprs st)f)(fun fn=>option_map(EApp fn)(table_get(st_exprs st)a))
|ERLam t b=>optionBind(table_get(st_exprs st)t)(fun ty=>option_map(ELam ty)(table_get(st_exprs st)b))
|ERForall t b=>optionBind(table_get(st_exprs st)t)(fun ty=>option_map(EForall ty)(table_get(st_exprs st)b))
|ERLet t v b=>optionBind(table_get(st_exprs st)t)(fun ty=>optionBind(table_get(st_exprs st)v)(fun value=>option_map(ELet ty value)(table_get(st_exprs st)b)))
|ERProj n j s=>optionBind(table_get(st_names st)n)(fun name=>option_map(EProj name j)(table_get(st_exprs st)s))
|ERNatVal n=>Some(ELit(LitNat n))|ERStrVal bytes=>Some(ELit(LitStr bytes))end.
Theorem raw_expression_application st i record after:
 Frontend.applyLine st(rawExprLine i record)=inr after->
 table_bound(st_exprs st)i=false /\exists value,rawExprOf st record=Some value /\
 after=mkStateD(st_names st)(st_levels st)((i,value)::st_exprs st)(st_decls st).
Proof.
 intro Run;destruct record;cbn[Frontend.applyLine rawExprLine]in Run;
 destruct(table_bound(st_exprs st)i)eqn:Fresh;try discriminate.
 all:repeat match type of Run with
 |context[match ?x with Some _=>_ |None=>_ end]=>destruct x eqn:?;cbn in Run;try discriminate end.
 all:injection Run as Same;subst after;split;[reflexivity|].
 all:eexists;split;[cbn[rawExprOf optionBind];repeat match goal with H:?x=Some _|-context[?x]=>rewrite H end;reflexivity|reflexivity].
Qed.
End AguaLFrontRawExpression.
Print Assumptions AguaLFrontRawExpression.raw_expression_application.
