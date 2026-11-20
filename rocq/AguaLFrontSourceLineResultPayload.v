(** Meaning of actual six-word line records. Declaration payloads are
    intentionally re-parsed by apply_dline; line_rec establishes their
    validation endpoint. Numeric equality retains the actual NONE guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontLineRecClose AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineClose AguaLFrontSourceLinePayload
 AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontLineRecClose AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineClose AguaLFrontSourceLinePayload
 AguaLFrontSourcePayloadNatural ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineResultPayload.
Definition LineOutputWords m line tag index a b c:Prop:=match line with
 |LRName i r=>NaturalValue index i /\ LinePayloadWords m(LPName r)tag a b c
 |LRLevel i r=>NaturalValue index i /\ LinePayloadWords m(LPLevel r)tag a b c
 |LRExpr i r=>NaturalValue index i /\ LinePayloadWords m(LPExpr r)tag a b c
 |LRDecl _=>True|LRHeader=>tag=W 7|LRBlank=>False end.
Definition LineResultPayload m result values:Prop:=match result with
 |Failure _ _=>True
 |Success line _=>LineOutputWords m line(nth 1 values(W 0))(nth 2 values(W 0))
 (nth 3 values(W 0))(nth 4 values(W 0))(nth 5 values(W 0))end.
Definition LineOptionPayload m result values:Prop:=match result with
 |None=>True|Some(line,ending)=>LineResultPayload m(Success line ending)values end.
Lemma result_option_payload m r values:
 LineOptionPayload m(AguaLFrontSourceObjectPrefix.AguaLFrontSourceObjectPrefix.successOnly r)values=
 LineResultPayload m r values.
Proof. destruct r;reflexivity. Qed.
Theorem line_close_payload m s position want kind index pl:
 LinePayloadState m index pl s->locals s 2%nat=W(Z.of_nat kind)->
 locals s 3%nat=W(Z.of_nat(linePayloadKind pl))->(kind<=3)%nat->
 LineResultPayload m(lineCloseSource position want kind index pl)
 (lineRecCloseValue(lineSourceMember s(MemberClose position want))).
Proof.
 intros Related Kind Payload Bound;unfold lineRecCloseValue,lineCloseSource;
 cbn[lineSourceMember setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb].
 rewrite Kind,Payload;destruct kind as[|[|[|[|extra]]]];try lia;destruct pl;destruct want;
 cbn[linePayloadKind wantCode isAbsent Nat.eqb negb andb orb Z.of_nat LineResultPayload LineOutputWords nth];
 first[exact I|exact Related|exact(proj2 Related)].
Qed.
End AguaLFrontSourceLineResultPayload.
Print Assumptions AguaLFrontSourceLineResultPayload.line_close_payload.
