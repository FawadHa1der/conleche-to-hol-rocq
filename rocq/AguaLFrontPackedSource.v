(** Exact source records and syntax meanings for application/lambda/forall. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax Frontend X64Words AguaL ScanTypes AguaLArenaExprGraph AguaLArenaExprPackedUpdate
 AguaLArenaExprDenotation AguaLArenaExprMeaningExtension AguaLArenaExprSyntax AguaLFrontPackedDispatch
 AguaLFrontSourcePayloadNatural AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload.
Import ListNotations X64Words AguaL ScanTypes AguaLArenaExprGraph AguaLArenaExprPackedUpdate
 AguaLArenaExprDenotation AguaLArenaExprMeaningExtension AguaLArenaExprSyntax AguaLFrontPackedDispatch
 AguaLFrontSourcePayloadNatural AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload.
Unset Implicit Arguments.
Module AguaLFrontPackedSource.
Definition packedSourceRecord k a b:=match k with PApp=>ERApp a b|PLam=>ERLam a b|PForall=>ERForall a b end.
Definition packedFrontendLine k i a b:=match k with PApp=>LRExprApp i a b|PLam=>LRExprLam i a b|PForall=>LRExprForall i a b end.
Definition packedSyntax k a b:=match k with PApp=>EApp a b|PLam=>ELam a b|PForall=>EForall a b end.
Theorem packed_source_payload k m i x y tag index a b c:
 LineOutputWords m(LRExpr i(packedSourceRecord k x y))tag index a b c->
 NaturalValue index i /\ tag=packedSourceTag k /\ NaturalValue a x /\ NaturalValue b y.
Proof. destruct k;exact(fun P=>P). Qed.
Theorem packed_source_apply k st i x y a b:
 table_bound(st_exprs st)i=false->table_get(st_exprs st)x=Some a->table_get(st_exprs st)y=Some b->
 applyLine st(packedFrontendLine k i x y)=
 inr(mkStateD(st_names st)(st_levels st)((i,packedSyntax k a b)::st_exprs st)(st_decls st)).
Proof. intros Missing A B;destruct k;cbn[packedFrontendLine packedSyntax applyLine];rewrite Missing,A,B;reflexivity. Qed.
Theorem packed_source_meaning k names levels lists graph h av bv a b:
 exprView graph h=Some(packedExprNode k av bv)->
 FrontExprMeaning names levels lists graph av a->FrontExprMeaning names levels lists graph bv b->
 FrontExprMeaning names levels lists graph h(packedSyntax k a b).
Proof.
 intros View A B;unfold FrontExprMeaning in *;destruct k;cbn[packedSyntax syntaxToExpr];
 first[eapply denotes_app|eapply denotes_lam|eapply denotes_forall];eassumption.
Qed.
End AguaLFrontPackedSource.
Print Assumptions AguaLFrontPackedSource.packed_source_meaning.
