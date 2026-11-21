(** The complete literal intern result updates the concrete expression graph,
    preserves all old views and identifies the returned mathematical literal. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore
 AguaLArenaLiteralInternModel AguaLArenaLiteralInternExtends AguaLArenaLiteralKeyView
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaExprLiteralUpdate AguaLArenaExprLiteralObserved AguaLArenaExprLiteralExtension.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaProtectedObservations
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore
 AguaLArenaLiteralInternModel AguaLArenaLiteralInternExtends AguaLArenaLiteralKeyView
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback AguaLArenaExprBvarExtension
 AguaLArenaExprLiteralUpdate AguaLArenaExprLiteralObserved AguaLArenaExprLiteralExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralModelObserved.
Local Opaque U W literalInternModel.
Theorem literal_model_observed graph m final persistent scratch key dd literal value:
 LiteralGraphStore graph m persistent scratch->ExprObserved graph m->ConstructorFrame CLit m final->U value<hmodulus->
 literalRawValue key=Some literal->
 (let '(h,persistent',scratch'):=literalInternModel key dd(exprScratchOpen graph)persistent scratch in
 decode value=h /\LiteralRawStore final(exprScratchOpen graph)persistent' scratch')->
 exists graph' persistent' scratch',ExprObserved graph' final /\LiteralGraphStore graph' final persistent' scratch' /\
 ExprViewsExtend graph graph' /\physicalExprView final value=Some(NodeLit literal).
Proof.
 intros[Store ValidP ValidS ProjP ProjS]Observed Frame Fit Literal Post.
 pose proof(literal_intern_extends key dd(exprScratchOpen graph)persistent scratch)as Extend.
 pose proof(literal_intern_key key dd(exprScratchOpen graph)persistent scratch)as Key.
 pose proof(literal_intern_valid key dd(exprScratchOpen graph)persistent scratch literal ValidP ValidS Literal)as Valid.
 destruct(literalInternModel key dd(exprScratchOpen graph)persistent scratch)as[[handle nextP]nextS]eqn:Model.
 destruct Post as[Decoded After];destruct Extend as[EP ES];destruct Valid as[VP VS].
 pose proof(literal_update_observed graph m final nextP nextS Observed Frame VP VS After)as AfterObserved.
 exists(exprLiteralUpdate graph(literalProjectedRows nextP)(literalProjectedRows nextS)),nextP,nextS.
 split;[exact AfterObserved|split].
 - constructor;try assumption;reflexivity.
 - split.
   + apply literal_update_extends;[rewrite ProjP;apply literal_projected_extends;exact EP|rewrite ProjS;apply literal_projected_extends;exact ES].
   + rewrite(expr_view_readback _ _ value AfterObserved);rewrite <-Decoded in Key.
     destruct After as[_[Open[P[S Rest]]]];destruct Key as[Found|[Active Found]].
     * apply(literal_key_view(exprLiteralUpdate graph(literalProjectedRows nextP)(literalProjectedRows nextS))final(W 0)nextP key literal value);
       [reflexivity|exact Fit|exact P|reflexivity|exact Literal|exact Found|reflexivity].
     * apply(literal_key_view(exprLiteralUpdate graph(literalProjectedRows nextP)(literalProjectedRows nextS))final(W 1)nextS key literal value);
       [reflexivity|exact Fit|exact S|reflexivity|exact Literal|exact Found|exact Active].
Qed.
End AguaLArenaLiteralModelObserved.
Print Assumptions AguaLArenaLiteralModelObserved.literal_model_observed.
