(** The actual next_member assignment in sub_rec is the typed source member
    view, including the precise closing position and field value cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontMemberTotal AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectMember
 AguaLFrontSubRecordBody AguaLFrontSubRecordClose AguaLFrontSubRecordField.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontMemberTotal AguaLFrontSourceMemberModel AguaLFrontSourceMemberLoop
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectMember
 AguaLFrontSubRecordBody AguaLFrontSubRecordClose AguaLFrontSubRecordField.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordMember.
Definition subMemberState s view:=setLocs s[10%nat;11%nat;4%nat;12%nat;13%nat](encodeMember(viewWords view)).
Theorem member_value_view m i want:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 nextMemberValue m(W(Z.of_nat i))(W(Z.of_nat(wantCode want)))=
 encodeMember(viewWords(memberView(frontInput m)i want)).
Proof.
 intros Size Index;rewrite member_value_source by exact Size.
 rewrite word_constant_value by lia;rewrite Nat2Z.id.
 replace(Z.to_nat(U(W(Z.of_nat(wantCode want)))))with(wantCode want)by(destruct want;reflexivity).
 rewrite member_words;reflexivity.
Qed.
Theorem sub_body_view fuel value s m i want:
 heap s=m ->locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 subBodyModel fuel value s=subAfterModel fuel value(subMemberState s(memberView(frontInput m)i want)).
Proof.
 intros Heap Cursor Want Size Index;unfold subBodyModel,subMemberState;
 rewrite Heap,Cursor,Want,member_value_view by assumption;reflexivity.
Qed.
Lemma sub_after_bad fuel value s:
 subAfterModel fuel value(subMemberState s MemberBad)=Some(Returned subRecordError,subMemberState s MemberBad).
Proof. reflexivity. Qed.
Lemma sub_after_close fuel value s position want:
 subAfterModel fuel value(subMemberState s(MemberClose position want))=
 Some(Returned(subCloseValue(subMemberState s(MemberClose position want))),subMemberState s(MemberClose position want)).
Proof. reflexivity. Qed.
Lemma sub_after_field fuel value s position key index:
 subAfterModel fuel value(subMemberState s(MemberField position key index))=
 subFieldModel fuel value(subMemberState s(MemberField position key index)).
Proof. reflexivity. Qed.
Lemma sub_member_heap s view:heap(subMemberState s view)=heap s.
Proof. destruct view;reflexivity. Qed.
Lemma sub_member_configuration s view:
 locals(subMemberState s view)1%nat=locals s 1%nat /\
 locals(subMemberState s view)2%nat=locals s 2%nat.
Proof. destruct view;split;reflexivity. Qed.
End AguaLFrontSourceRecordMember.
Print Assumptions AguaLFrontSourceRecordMember.sub_body_view.
