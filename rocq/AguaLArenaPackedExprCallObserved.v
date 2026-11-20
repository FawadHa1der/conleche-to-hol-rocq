(** Real application/lambda/forall interning preserves all physical expression
    observations and previous handles, and establishes the returned packed node.
    Its 32-bit result bound is the guard enforced by actual apply_expr. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke
 AguaLArenaPackedInternCode AguaLArenaPackedInternCorrect AguaLArenaPackedInternModel AguaLArenaPackedInternExtends AguaLArenaWordInternModel
 AguaLArenaPackedInternCallProtected AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension AguaLArenaExprPackedUpdate AguaLArenaExprPackedObserved AguaLArenaExprPackedExtension AguaLArenaPackedExprKeyView.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackedPushInvoke
 AguaLArenaPackedInternCode AguaLArenaPackedInternCorrect AguaLArenaPackedInternModel AguaLArenaPackedInternExtends AguaLArenaWordInternModel
 AguaLArenaPackedInternCallProtected AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation
 AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension AguaLArenaExprPackedUpdate AguaLArenaExprPackedObserved AguaLArenaExprPackedExtension AguaLArenaPackedExprKeyView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedExprCallObserved.
Local Opaque U W.
Theorem packed_expr_call_observed k graph p fuel name findName pushName pb sb s a b values final:
 WordBases(constructorSchema(packedExprConstructor k))pb sb->ExprObserved graph(heap s)->
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))(packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair(heap s)(exprScratchOpen graph)
 (packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph))->
 lookup p findName=Some(exactKeyedFind(slotArray(constructorSchema(packedExprConstructor k)))2)->lookup p pushName=Some(completePackedPush(constructorSchema(packedExprConstructor k)))->
 lookup p name=Some(exactPackedIntern findName pushName pb sb)->
 invoke p(exec p fuel)name[a;b]s=Ok(values,final)->U(hd(W 0)values)<hmodulus->
 locals final=locals s /\ exists graph' value,values=[value] /\ ExprObserved graph'(heap final) /\
 PairStore word ExprKind(constructorSchema(packedExprConstructor k))(packedFieldLow(constructorSchema(packedExprConstructor k)))(packedFieldHigh(constructorSchema(packedExprConstructor k)))fnvPair(heap final)(exprScratchOpen graph')
 (packedExprRows k(persistentExprs graph'))(packedExprRows k(scratchExprs graph')) /\
 ExprViewsExtend graph graph' /\ physicalExprView(heap final)value=Some(packedExprNode k a b).
Proof.
 intros Bases Observed Store Find Push Lookup Run Fit.
 pose proof(proj2(packed_intern_call_protected word ExprKind(packedExprConstructor k)p fuel name findName pushName pb sb s a b
 (exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph))values final ltac:(destruct k;reflexivity)Store Find Push Lookup Run))as Frame.
 destruct(packed_intern_correct word ExprKind(constructorSchema(packedExprConstructor k))p fuel name findName pushName pb sb
 s a b values final(exprScratchOpen graph)(packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph))(W 0)
 (constructor_schema_wf(packedExprConstructor k))ltac:(destruct k;reflexivity)Bases Store Find Push Lookup Run)
 as[A[B[Locals[value[Values Post]]]]].
 rewrite Values in Fit;cbn[hd]in Fit.
 pose proof(packed_intern_extends word ExprKind(constructorSchema(packedExprConstructor k))(a,b)(W 0)(exprScratchOpen graph)
 (packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph)))as Extend.
 pose proof(packed_intern_key word ExprKind(constructorSchema(packedExprConstructor k))(a,b)(W 0)(exprScratchOpen graph)
 (packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph)))as Key.
 destruct(packedInternModel word ExprKind(constructorSchema(packedExprConstructor k))(a,b)(W 0)(exprScratchOpen graph)
 (packedExprRows k(persistentExprs graph))(packedExprRows k(scratchExprs graph)))as[[handle persistent]scratch]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES].
 pose proof(packed_update_observed k graph(heap s)(heap final)persistent scratch Observed Frame After)as AfterObserved.
 split;[exact Locals|];exists(exprPackedUpdate k graph persistent scratch),value;split;[exact Values|];split;[exact AfterObserved|];split.
 - cbn[exprPackedUpdate persistentExprs scratchExprs exprScratchOpen];rewrite !packed_rows_updated;exact After.
 - split.
   + apply packed_update_extends;assumption.
   + rewrite(expr_view_readback _ _ value AfterObserved);rewrite <-Decoded in Key.
   destruct After as[_[Open[P[S Rest]]]];destruct Key as[Found|[Active Found]].
     * apply(packed_expr_key_view k(exprPackedUpdate k graph persistent scratch)(heap final)(W 0)(a,b)value);
     [reflexivity|exact Fit|ltac:(rewrite packed_rows_update0;exact P)|ltac:(rewrite packed_rows_update0;exact Found)|reflexivity].
     * apply(packed_expr_key_view k(exprPackedUpdate k graph persistent scratch)(heap final)(W 1)(a,b)value);
     [reflexivity|exact Fit|ltac:(rewrite packed_rows_update1;exact S)|ltac:(rewrite packed_rows_update1;exact Found)|exact Active].
Qed.
End AguaLArenaPackedExprCallObserved.
Print Assumptions AguaLArenaPackedExprCallObserved.packed_expr_call_observed.
