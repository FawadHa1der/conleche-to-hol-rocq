(** Actual line_rec cursor, comma state, index kind and payload kind agree
    with direct source control. Payload values remain separate obligations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMemberTotal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceRecordMember
 AguaLFrontLineRecIteration ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMemberTotal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceRecordMember
 AguaLFrontLineRecIteration ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineState.
Definition linePayloadKind pl:=match pl with LPAbsent=>0%nat|LPName _=>1%nat|LPLevel _=>2%nat|
 LPExpr _=>3%nat|LPDecl _=>4%nat|LPHeader=>5%nat end.
Definition lineSourceMember s view:=setLocs s[9%nat;10%nat;1%nat;11%nat;12%nat](encodeMember(viewWords view)).
Record LineSourceState m i want kind payload s:Prop:={
 line_source_heap:heap s=m;line_source_cursor:locals s 0%nat=W(Z.of_nat i);
 line_source_want:locals s 1%nat=W(Z.of_nat(wantCode want));
 line_source_kind:locals s 2%nat=W(Z.of_nat kind);
 line_source_payload:locals s 3%nat=W(Z.of_nat(linePayloadKind payload))}.
Theorem line_iteration_view readers s m i want kind payload:
 LineSourceState m i want kind payload s->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->Z.of_nat i<wordModulus->
 lineRecIterationModel readers s=lineRecAfterModel readers(lineSourceMember s(memberView(frontInput m)i want)).
Proof.
 intros[Heap Cursor Want Kind Payload]Size Index;unfold lineRecIterationModel,lineRecMemberState,lineSourceMember.
 rewrite Heap,Cursor,Want,member_value_view by assumption;reflexivity.
Qed.
Lemma line_source_bad readers s:
 lineRecAfterModel readers(lineSourceMember s MemberBad)=
 (Returned AguaLFrontLineRecCode.AguaLFrontLineRecCode.lineRecError,lineSourceMember s MemberBad).
Proof. reflexivity. Qed.
Lemma line_source_close readers s position want:
 lineRecAfterModel readers(lineSourceMember s(MemberClose position want))=
 (Returned(AguaLFrontLineRecClose.AguaLFrontLineRecClose.lineRecCloseValue(lineSourceMember s(MemberClose position want))),
 lineSourceMember s(MemberClose position want)).
Proof. reflexivity. Qed.
Lemma line_source_field readers s position key value:
 lineRecAfterModel readers(lineSourceMember s(MemberField position key value))=
 lineRecContinueModel readers(lineSourceMember s(MemberField position key value)).
Proof. reflexivity. Qed.
Lemma line_source_member_heap s view:heap(lineSourceMember s view)=heap s.
Proof. destruct view;reflexivity. Qed.
End AguaLFrontSourceLineState.
Print Assumptions AguaLFrontSourceLineState.line_iteration_view.
