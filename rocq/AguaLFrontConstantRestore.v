(** Reuse the earlier seven-constructor frontend without requiring unexposed
    logical graph-shape facts: restore the physically unchanged constant table.
    Equality of physical observations proves all expression meanings unchanged. *)
From ConLeche Require Import AguaLArenaExprGraph AguaLArenaExprConstUpdate AguaLArenaExprObservation AguaLArenaExprConstObserved
 AguaLArenaExprObservedEquivalent AguaLArenaExprBvarExtension AguaLArenaExtraConstructorFrame
 AguaLFrontConstantPrefixFrame AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Import AguaLArenaExprGraph AguaLArenaExprConstUpdate AguaLArenaExprObservation AguaLArenaExprConstObserved
 AguaLArenaExprObservedEquivalent AguaLArenaExprBvarExtension AguaLArenaExtraConstructorFrame
 AguaLFrontConstantPrefixFrame AguaLFrontTripleExprStores AguaLFrontConstantSevenStores.
Unset Implicit Arguments.
Module AguaLFrontConstantRestore.
Definition restoreConstantGraph old graph:=exprConstUpdate graph(constRows(persistentExprs old))(constRows(scratchExprs old)).
Theorem restore_constant_stores old graph m:ExprObserved graph m->TripleExprStores graph m->ConstExprStore old m->
 ExprObserved(restoreConstantGraph old graph)m /\TripleExprStores(restoreConstantGraph old graph)m /\
 ConstExprStore(restoreConstantGraph old graph)m /\ExprViewsExtend graph(restoreConstantGraph old graph).
Proof.
 intros Observed Stores Consts.
 assert(Open:exprScratchOpen old=exprScratchOpen graph).
 { destruct Observed as[Open _];destruct Consts as[[_[Old _]]_];congruence. }
 assert(Consts':ConstExprStore(restoreConstantGraph old graph)m).
 { unfold ConstExprStore,restoreConstantGraph in *;cbn[exprConstUpdate exprScratchOpen persistentExprs scratchExprs exprWithConsts constRows];rewrite <-Open;exact Consts. }
 assert(After:ExprObserved(restoreConstantGraph old graph)m).
 { unfold restoreConstantGraph;apply const_update_observed with(m:=m);[exact Observed|apply extra_frame_refl|].
   unfold ConstExprStore in Consts;rewrite <-Open;exact(proj1 Consts). }
 split;[exact After|split;[unfold restoreConstantGraph;apply triple_stores_constant_update with(m:=m);[apply extra_frame_refl|exact Stores]|split;[exact Consts'|]]].
 exact(observed_expr_extend graph _ m Observed After).
Qed.
End AguaLFrontConstantRestore.
Print Assumptions AguaLFrontConstantRestore.restore_constant_stores.
