(** Actual full let/projection interning updates precisely its finite tables,
    preserves all ten physical views and establishes the returned node. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaProtectedObservations AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaExprTripleUpdate AguaLArenaExprTripleObserved AguaLArenaExprTripleExtension
 AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTripleInternCode AguaLArenaTripleInternModel AguaLArenaTripleInternCorrect AguaLArenaTripleInternExtends AguaLArenaTripleExprKeyView.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordInternModel
 AguaLArenaProtectedObservations AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaExprTripleUpdate AguaLArenaExprTripleObserved AguaLArenaExprTripleExtension
 AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTripleInternCode AguaLArenaTripleInternModel AguaLArenaTripleInternCorrect AguaLArenaTripleInternExtends AguaLArenaTripleExprKeyView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleExprCallObserved.
Local Opaque U W.
Theorem triple_expr_call_observed kind graph p fuel name findName pushName pb sb s a b c values final:
 TripleFits kind a b c->WordBases(constructorSchema(tripleExprConstructor kind))pb sb->ExprObserved graph(heap s)->
 TripleStore kind(heap s)(exprScratchOpen graph)(tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph))->
 lookup p findName=Some(exactTripleFind kind)->lookup p pushName=Some(completeTriplePush kind)->
 lookup p name=Some(exactTripleIntern kind findName pushName pb sb)->
 invoke p(exec p fuel)name[a;b;c]s=Ok(values,final)->U(hd(W 0)values)<hmodulus->
 locals final=locals s /\ConstructorFrame(tripleExprConstructor kind)(heap s)(heap final) /\
 exists graph' value,values=[value] /\ExprObserved graph'(heap final) /\
 TripleStore kind(heap final)(exprScratchOpen graph')(tripleExprRows kind(persistentExprs graph'))(tripleExprRows kind(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\physicalExprView(heap final)value=Some(tripleExprNode kind a b c).
Proof.
 intros Args Bases Observed Store Find Push Lookup Run Fit.
 destruct(triple_intern_correct kind p fuel name findName pushName pb sb s a b c values final(exprScratchOpen graph)
 (tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph))(W 0)
 Args Bases Store Find Push Lookup Run)as[Locals[Frame[value[Values Post]]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 pose proof(triple_intern_extends kind(a,b,c)(W 0)(exprScratchOpen graph)
 (tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph)))as Extend.
 pose proof(triple_intern_key kind(a,b,c)(W 0)(exprScratchOpen graph)
 (tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph)))as Key.
 destruct(tripleInternModel kind(a,b,c)(W 0)(exprScratchOpen graph)
 (tripleExprRows kind(persistentExprs graph))(tripleExprRows kind(scratchExprs graph)))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 pose proof(triple_update_observed kind graph(heap s)(heap final)persistent scratch Observed Frame After)as AfterObserved.
 split;[exact Locals|];split;[exact Frame|];exists(exprTripleUpdate kind graph persistent scratch),value;
 split;[exact Values|];split;[exact AfterObserved|];split.
 - cbn[exprTripleUpdate exprScratchOpen persistentExprs scratchExprs];rewrite !triple_rows_updated;exact After.
 - split;[apply triple_update_extends;assumption|].
   rewrite(expr_view_readback _ _ value AfterObserved);rewrite <-Decoded in Key.
   destruct After as[_[Open[P[S Rest]]]];destruct Key as[Found|[Active Found]].
   + apply(triple_expr_key_view kind(exprTripleUpdate kind graph persistent scratch)(heap final)(W 0)(a,b,c)value);
     [reflexivity|exact Fit|rewrite triple_rows_update0;exact P|rewrite triple_rows_update0;exact Found|reflexivity].
   + apply(triple_expr_key_view kind(exprTripleUpdate kind graph persistent scratch)(heap final)(W 1)(a,b,c)value);
     [reflexivity|exact Fit|rewrite triple_rows_update1;exact S|rewrite triple_rows_update1;exact Found|exact Active].
Qed.
End AguaLArenaTripleExprCallObserved.
Print Assumptions AguaLArenaTripleExprCallObserved.triple_expr_call_observed.
