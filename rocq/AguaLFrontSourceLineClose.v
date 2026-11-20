(** Exact direct source line closing compatibility and trailing-comma check.
    Source record values are retained, while the endpoint equality itself is
    independent of representation of their numeric and allocated payloads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecClose AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontLineRecClose AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceNatListWords AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineClose.
Definition lineCloseSource position want kind index pl:Result LineRec:=
 if want&&(negb(Nat.eqb kind 0)||negb(isAbsent pl))then Failure expectedKey position else
 match pl,kind with LPName r,1%nat=>Success(LRName index r)(Datatypes.S position)
 |LPLevel r,2%nat=>Success(LRLevel index r)(Datatypes.S position)
 |LPExpr r,3%nat=>Success(LRExpr index r)(Datatypes.S position)
 |LPDecl d,0%nat=>Success(LRDecl d)(Datatypes.S position)
 |LPHeader,0%nat=>Success LRHeader(Datatypes.S position)
 |LPAbsent,_=>Failure missingKey position|_,_=>Failure mixedKeys position end.
Theorem line_close_source s position want kind index pl:
 locals s 2%nat=W(Z.of_nat kind)->locals s 3%nat=W(Z.of_nat(linePayloadKind pl))->(kind<=3)%nat->
 hd(W 0)(lineRecCloseValue(lineSourceMember s(MemberClose position want)))=
 W(Z.of_nat(readerEnd(lineCloseSource position want kind index pl))).
Proof.
 intros Kind Payload Bound;unfold lineRecCloseValue,lineCloseSource;
 cbn[lineSourceMember setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb].
 rewrite Kind,Payload;destruct kind as[|[|[|[|extra]]]];try lia;destruct pl;destruct want;
 cbn[linePayloadKind wantCode isAbsent readerEnd Nat.eqb negb andb orb Z.of_nat];
 change(W 1)with(W(Z.of_nat 1));try rewrite natural_increment;reflexivity.
Qed.
End AguaLFrontSourceLineClose.
Print Assumptions AguaLFrontSourceLineClose.line_close_source.
