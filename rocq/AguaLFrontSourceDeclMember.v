(** The actual declaration member call is the exact typed direct-source
    member view, retaining its closing/key position and value cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontMemberTotal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceRecordMember
 AguaLFrontDeclIteration.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontMemberTotal
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceRecordMember
 AguaLFrontDeclIteration.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclMember.
Definition declSourceMember s view:=setLocs s[3%nat;4%nat;1%nat;5%nat;6%nat](encodeMember(viewWords view)).
Record DeclState m i want seen s:Prop:={
 decl_heap:heap s=m;decl_cursor:locals s 0%nat=W(Z.of_nat i);
 decl_want:locals s 1%nat=W(Z.of_nat(wantCode want));decl_seen:locals s 2%nat=W(Z.of_nat seen)}.
Theorem decl_iteration_view read fields required s m i want seen:
 DeclState m i want seen s->
 Z.of_nat(List.length(bytes m 243))<wordModulus->Z.of_nat i<wordModulus->
 declIterationModel read fields required s=
 declAfterModel read fields required(declSourceMember s(memberView(frontInput m)i want)).
Proof.
 intros[Heap Cursor Want Seen]Size Index;unfold declIterationModel,declMemberState,declSourceMember.
 rewrite Heap,Cursor,Want,member_value_view by assumption;reflexivity.
Qed.
Lemma decl_source_bad read fields required s:
 declAfterModel read fields required(declSourceMember s MemberBad)=(Returned[W 0],declSourceMember s MemberBad).
Proof. reflexivity. Qed.
Lemma decl_source_close read fields required s position want:
 declAfterModel read fields required(declSourceMember s(MemberClose position want))=
 (Returned[AguaLFrontDeclClose.AguaLFrontDeclClose.declCloseValue required(declSourceMember s(MemberClose position want))],
 declSourceMember s(MemberClose position want)).
Proof. reflexivity. Qed.
Lemma decl_source_field read fields required s position key value:
 declAfterModel read fields required(declSourceMember s(MemberField position key value))=
 declContinueModel read fields(declSourceMember s(MemberField position key value)).
Proof. reflexivity. Qed.
Lemma decl_source_member_heap s view:heap(declSourceMember s view)=heap s.
Proof. destruct view;reflexivity. Qed.
Lemma decl_source_member_seen s view:locals(declSourceMember s view)2%nat=locals s 2%nat.
Proof. destruct view;reflexivity. Qed.
End AguaLFrontSourceDeclMember.
Print Assumptions AguaLFrontSourceDeclMember.decl_iteration_view.
