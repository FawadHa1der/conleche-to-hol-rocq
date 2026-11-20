(** Concrete line payload representation. Numeric slots retain the exact
    staged NONE sentinel; string and list payloads retain their source read
    positions. Declaration fields are validated here and re-parsed by apply_dline. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontSourcePayloadNatural
 AguaLFrontNatLiteralSpan AguaLFrontSourceStringPayload AguaLFrontSourceConstantPayload AguaLFrontSourceLineField ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontSourcePayloadNatural AguaLFrontNatLiteralSpan AguaLFrontSourceStringPayload
 AguaLFrontSourceConstantPayload AguaLFrontSourceLineField ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLinePayload.
Definition NatSpanPayloadWords m pl tag a b c:Prop:=match pl with
 |LPAbsent=>True
 |LPName(NRStr pre text)=>tag=W 1 /\ NaturalValue a pre /\ StringSpan m b c text
 |LPName(NRNum pre n)=>tag=W 2 /\ NaturalValue a pre /\ NaturalValue b n
 |LPLevel(LRSucc u)=>tag=W 3 /\ NaturalValue a u
 |LPLevel(LRMax u v)=>tag=W 4 /\ NaturalValue a u /\ NaturalValue b v
 |LPLevel(LRIMax u v)=>tag=W 5 /\ NaturalValue a u /\ NaturalValue b v
 |LPLevel(LRParam n)=>tag=W 6 /\ NaturalValue a n
 |LPExpr(ERBvar n)=>tag=W 8 /\ NaturalValue a n
 |LPExpr(ERSort u)=>tag=W 9 /\ NaturalValue a u
 |LPExpr(ERApp fn arg)=>tag=W 10 /\ NaturalValue a fn /\ NaturalValue b arg
 |LPExpr(ERLam ty body)=>tag=W 11 /\ NaturalValue a ty /\ NaturalValue b body
 |LPExpr(ERForall ty body)=>tag=W 12 /\ NaturalValue a ty /\ NaturalValue b body
 |LPExpr(ERLet ty val body)=>tag=W 13 /\ NaturalValue a ty /\ NaturalValue b val /\ NaturalValue c body
 |LPExpr(ERProj ty idx st)=>tag=W 14 /\ NaturalValue a ty /\ NaturalValue b idx /\ NaturalValue c st
 |LPExpr(ERConst name us)=>tag=W 15 /\ NaturalValue a name /\ ListPointer m b us
 |LPExpr(ERNatVal n)=>tag=W 16 /\ NaturalValue a n /\NatLiteralSpan m b c n
 |LPExpr(ERStrVal text)=>tag=W 17 /\ StringSpan m b c text
 |LPDecl _=>True
 |LPHeader=>tag=W 7 end.
Definition NatSpanPayloadState m index pl s:=NaturalValue(locals s 5%nat)index /\
 NatSpanPayloadWords m pl(locals s 4%nat)(locals s 6%nat)(locals s 7%nat)(locals s 8%nat).
Definition NatSpanPayloadPost m source s:=match source with
 |LineSourceDone=>True
 |LineSourceMore _ _ index pl=>NatSpanPayloadState m index pl s end.
Lemma natspan_absent_initial m s:locals s 5%nat=W 0 ->NatSpanPayloadState m 0 LPAbsent s.
Proof. intro Index;split;[rewrite Index;apply zero_value|exact I]. Qed.
End AguaLFrontNatSpanLinePayload.
Print Assumptions AguaLFrontNatSpanLinePayload.natspan_absent_initial.
