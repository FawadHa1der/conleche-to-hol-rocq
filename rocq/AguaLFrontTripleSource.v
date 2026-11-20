(** Exact let/projection source records and concrete syntax meanings. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax Frontend X64Words AguaL ScanTypes AguaLArenaExprGraph AguaLArenaTripleExprLayout
 AguaLArenaExprDenotation AguaLArenaExprMeaningExtension AguaLArenaExprSyntax AguaLFrontExprTripleAccepted
 AguaLFrontSourcePayloadNatural AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload.
Import ListNotations X64Words AguaL ScanTypes AguaLArenaExprGraph AguaLArenaTripleExprLayout
 AguaLArenaExprDenotation AguaLArenaExprMeaningExtension AguaLArenaExprSyntax AguaLFrontExprTripleAccepted
 AguaLFrontSourcePayloadNatural AguaLFrontSourceLinePayload AguaLFrontSourceLineResultPayload.
Unset Implicit Arguments.
Module AguaLFrontTripleSource.
Definition tripleSourceRecord kind a b c:=match kind with TLet=>ERLet a b c|TProj=>ERProj a b c end.
Definition tripleFrontendLine kind i a b c:=match kind with TLet=>LRExprLet i a b c|TProj=>LRExprProj i a b c end.
Theorem triple_source_payload kind m i x y z tag index a b c:
 LineOutputWords m(LRExpr i(tripleSourceRecord kind x y z))tag index a b c->
 NaturalValue index i /\tag=tripleSourceTag kind /\NaturalValue a x /\NaturalValue b y /\NaturalValue c z.
Proof. destruct kind;exact(fun P=>P). Qed.
Theorem let_source_apply st i x y z a b c:
 table_bound(st_exprs st)i=false->table_get(st_exprs st)x=Some a->table_get(st_exprs st)y=Some b->table_get(st_exprs st)z=Some c->
 applyLine st(LRExprLet i x y z)=inr(mkStateD(st_names st)(st_levels st)((i,ELet a b c)::st_exprs st)(st_decls st)).
Proof. intros Missing A B C;cbn[applyLine];rewrite Missing,A,B,C;reflexivity. Qed.
Theorem proj_source_apply st i x y z a c:
 table_bound(st_exprs st)i=false->table_get(st_names st)x=Some a->table_get(st_exprs st)z=Some c->
 applyLine st(LRExprProj i x y z)=inr(mkStateD(st_names st)(st_levels st)((i,EProj a y c)::st_exprs st)(st_decls st)).
Proof. intros Missing A C;cbn[applyLine];rewrite Missing,A,C;reflexivity. Qed.
Theorem let_source_meaning names levels lists graph h av bv cv a b c:
 exprView graph h=Some(NodeLet av bv cv)->FrontExprMeaning names levels lists graph av a->
 FrontExprMeaning names levels lists graph bv b->FrontExprMeaning names levels lists graph cv c->
 FrontExprMeaning names levels lists graph h(ELet a b c).
Proof. intros View A B C;unfold FrontExprMeaning in *;cbn[syntaxToExpr];eapply denotes_let;eassumption. Qed.
Theorem proj_source_meaning names levels lists graph h av b cv a c:
 exprView graph h=Some(NodeProj av b cv)->names av=Some a->FrontExprMeaning names levels lists graph cv c->
 FrontExprMeaning names levels lists graph h(EProj a(Z.to_nat(U b))c).
Proof. intros View A C;unfold FrontExprMeaning in *;cbn[syntaxToExpr];eapply denotes_proj;eassumption. Qed.
End AguaLFrontTripleSource.
Print Assumptions AguaLFrontTripleSource.let_source_meaning.
Print Assumptions AguaLFrontTripleSource.proj_source_meaning.
