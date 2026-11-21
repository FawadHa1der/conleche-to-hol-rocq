(** Restore the unchanged nonliteral stores after literal construction. The
    new literal rows come from the complete physical raw-key store. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprObservedEquivalent AguaLArenaExprBvarExtension AguaLArenaExprLiteralUpdate AguaLArenaExprLiteralObserved AguaLArenaLiteralRawProjection
 AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded AguaLFrontStringExprObserved AguaLFrontLiteralCallFrame AguaLFrontLiteralRestore
 AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaExprObservedEquivalent AguaLArenaExprBvarExtension AguaLArenaExprLiteralUpdate AguaLArenaExprLiteralObserved AguaLArenaLiteralRawProjection
 AguaLArenaLiteralGraphStore AguaLArenaLiteralPoolBounded AguaLFrontStringExprObserved AguaLFrontLiteralCallFrame AguaLFrontLiteralRestore
 AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLiteralConstructedGraph.
Theorem literal_constructed_graph old graph m final persistent scratch:
 LiteralCallFrame m final->LiteralPoolBounded m->ExprObserved old m->TripleExprStores old m->ConstExprStore old m->
 ExprObserved graph final->LiteralGraphStore graph final persistent scratch->
 let restored:=exprLiteralUpdate old(literalProjectedRows persistent)(literalProjectedRows scratch)in
 ExprObserved restored final /\TripleExprStores restored final /\ConstExprStore restored final /\LiteralGraphStore restored final persistent scratch /\ExprViewsExtend graph restored.
Proof.
 intros Call Bounds Before Stores Consts Observed[Raw VP VS PP PS];cbn zeta.
 pose proof Call as[written[Write[Prefix[Top Frame]]]].
 pose proof(string_expr_observed old m written Write Prefix Bounds Before)as Written.
 assert(Open:exprScratchOpen graph=exprScratchOpen old).
 { pose proof(proj1 Written)as A;pose proof(proj1 Observed)as B.
   rewrite(frame_control _ _ _ _ _ Frame)in B by discriminate;congruence. }
 rewrite Open in Raw.
 assert(After:ExprObserved(exprLiteralUpdate old(literalProjectedRows persistent)(literalProjectedRows scratch))final).
 { exact(literal_update_observed old written final persistent scratch Written Frame VP VS Raw). }
 split;[exact After|split].
 - apply literal_rows_triple_stores;exact(literal_call_triple_stores old m final Call Stores).
 - split;[exact(literal_call_constant_store old m final Call Consts)|split].
   + constructor;try assumption;reflexivity.
   + exact(observed_expr_extend graph _ final Observed After).
Qed.
End AguaLFrontLiteralConstructedGraph.
Print Assumptions AguaLFrontLiteralConstructedGraph.literal_constructed_graph.
