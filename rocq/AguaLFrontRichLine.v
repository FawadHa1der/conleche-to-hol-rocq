(** Conversion of all expression source constructors into the byte-valued
    intermediate. The Unicode interpretation is proved separately. *)
From ConLeche Require Import Frontend ScanTypes AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout
 AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontTenSourceRecord AguaLArenaExprGraph.
Import ScanTypes AguaLArenaExprPackedUpdate AguaLArenaTripleExprLayout AguaLFrontSevenSourceState AguaLFrontEightSourceState AguaLFrontTenSourceRecord AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLFrontRichLine.
Definition rawExprLine i record:=match record with
|ERBvar n=>LRExprBVar i n|ERSort u=>LRExprSort i u|ERConst n us=>LRExprConst i n us
|ERApp f a=>LRExprApp i f a|ERLam t b=>LRExprLam i t b|ERForall t b=>LRExprForall i t b
|ERLet t v b=>LRExprLet i t v b|ERProj n j s=>LRExprProj i n j s
|ERNatVal n=>LRExprNatVal i n|ERStrVal s=>LRExprStrVal i s end.
Theorem ten_frontend_raw i record:tenFrontendLine i record=rawExprLine i(tenScanRecord record).
Proof.
 destruct record as[[[n|u|k a b|k a b c]|n us]|[n|s]];try destruct k;reflexivity.
Qed.
End AguaLFrontRichLine.
Print Assumptions AguaLFrontRichLine.ten_frontend_raw.
