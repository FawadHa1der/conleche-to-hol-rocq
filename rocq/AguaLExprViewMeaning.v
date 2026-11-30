(** Actual successful expression views recover the source constructor tag
    and the already-related forall children or sort level handle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandleTagTable AguaLArenaExprGraph
 AguaLArenaExprDenotation AguaLArenaExprSyntax AguaLArenaExprObservation AguaLArenaExprPhysicalReadback
 AguaLArenaExprMeaningExtension AguaLArenaExprViewProjection AguaLExprViewCode AguaLExprViewExecution.
Import ListNotations X64Words AguaL AguaLArenaHandleTagTable AguaLArenaExprGraph
 AguaLArenaExprDenotation AguaLArenaExprSyntax AguaLArenaExprObservation AguaLArenaExprPhysicalReadback
 AguaLArenaExprMeaningExtension AguaLArenaExprViewProjection AguaLExprViewCode AguaLExprViewExecution.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLExprViewMeaning.
Definition sourceTag value:=match value with
 |Syntax.EBVar _=>0|Syntax.EFVar _ _=>1|Syntax.ESort _=>2|Syntax.EConst _ _=>3|Syntax.EApp _ _=>4
 |Syntax.ELam _ _=>5|Syntax.EForall _ _=>6|Syntax.ELet _ _ _=>7|Syntax.ELit _=>8|Syntax.EProj _ _ _=>9 end.
Definition SourcePayload names levels lists graph value a b:=match value with
 |Syntax.EForall ty body=>FrontExprMeaning names levels lists graph a ty/\FrontExprMeaning names levels lists graph b body
 |Syntax.ESort level=>levels a=Some level
 |_=>True end.
Local Opaque U W exec invoke.
Theorem expr_view_meaning p fuel names levels lists graph s h value returned final:
 lookup p "e_view"=Some(exactExprView arenaTagTable)->
 ExprObserved graph(heap s)->FrontExprMeaning names levels lists graph h value->
 invoke p(exec p fuel)"e_view"[h]s=Ok(returned,final)->
 final=s/\exists a b c,returned=[W(sourceTag value);a;b;c]/\SourcePayload names levels lists graph value a b.
Proof.
 intros Lookup Observed Meaning Run.
 destruct(expr_view p fuel arenaTagTable s h returned final Lookup Run)as[Final[a[b[c[Returned[Forall Sort]]]]]].
 split;[exact Final|];exists a,b,c.
 destruct value;cbn[sourceTag SourcePayload];unfold FrontExprMeaning in Meaning;cbn[syntaxToExpr]in Meaning;
 inversion Meaning;subst;
 match goal with View:exprView graph h=Some ?node|-_=>
  pose proof(physical_expr_projection(heap s)h node ltac:(rewrite(expr_view_readback graph(heap s)h Observed);exact View))as[Tag Payload]
 end;cbn[nodeTag NodePayload]in Tag,Payload.
 all:split;[rewrite Tag;reflexivity|try exact I].
 - specialize(Sort Tag);rewrite Sort,Payload;assumption.
 - destruct(Forall Tag)as[A B];destruct Payload as[Ty Body];rewrite A,B,Ty,Body;split;assumption.
Qed.
End AguaLExprViewMeaning.
Print Assumptions AguaLExprViewMeaning.expr_view_meaning.
