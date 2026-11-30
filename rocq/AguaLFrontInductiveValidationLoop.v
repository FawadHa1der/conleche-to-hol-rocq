(** A successful inductive source object forces the original validation loop
    to return the declaration dispatch tag zero, through its real two steps. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorResult ScanCursorIndDecl
 AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecIteration AguaLFrontLineRecClose
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields AguaLFrontSourceLineContinue
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload AguaLFrontInductiveValidationField.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult
 AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecIteration AguaLFrontLineRecClose
 AguaLFrontSourceMemberModel AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields AguaLFrontSourceLineContinue
 AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclRoutingPayload AguaLFrontInductiveValidationField.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveValidationLoop.
Local Opaque word byte U W sourceLineReaders lineRecContinueModel.
Lemma declaration_close_zero s position:
 locals s 2%nat=W 0->locals s 3%nat=W 4->locals s 4%nat=W 0->
 nth 1(lineRecCloseValue(lineSourceMember s(MemberClose position false)))(W 0)=W 0.
Proof.
 intros Kind Payload Tag;unfold lineRecCloseValue;
 cbn[lineSourceMember setLocs viewWords encodeMember map setLoc locals Nat.eqb hd tl].
 rewrite Kind,Payload,Tag;reflexivity.
Qed.
Theorem inductive_validation_loop count m s start position index record endpoint closing values last:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 LineSourceState m start true 0 LPAbsent s->locals s 4%nat=W 0->Z.of_nat start<wordModulus->
 memberView(frontInput m)start true=MemberField position kInductive index->
 ScanCursorIndDecl.scanIndDecl(frontInput m)index=Success record endpoint->(position<endpoint)%nat->
 memberView(frontInput m)endpoint false=MemberClose closing false->
 lineRecFuel count sourceLineReaders s=Some(values,last)->nth 1 values(W 0)=W 0.
Proof.
 intros Size Frame Zero Start Field Read Progress Close Run.
 destruct(member_field_bounds _ _ _ _ _ _ Field)as[Position[Index Bound]].
 destruct(member_close_bounds _ _ _ _ _ Close)as[Endpoint Closing].
 assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 destruct count as[|count];[discriminate|];cbn[lineRecFuel]in Run.
 rewrite(line_iteration_view sourceLineReaders s m start true 0 LPAbsent Frame Size Start),Field,line_source_field in Run.
 destruct(lineRecContinueModel sourceLineReaders(lineSourceMember s(MemberField position kInductive index)))as[q t]eqn:Step.
 pose proof(line_continue_source m s start true 0 0 LPAbsent position index kInductive q t Frame Size ltac:(lia)ltac:(lia)Step)as Post.
 rewrite(inductive_validation_field(frontInput m)position index record endpoint Read Progress)in Post.
 destruct Post as[Signal NextFrame];subst q.
 assert(NextZero:locals t 4%nat=W 0)by(rewrite(inductive_validation_tag sourceLineReaders s position index Normal t Step);exact Zero).
 destruct count as[|count];[discriminate|];cbn[lineRecFuel]in Run.
 rewrite(line_iteration_view sourceLineReaders t m endpoint false 0(LPDecl record)NextFrame Size ltac:(lia)),Close,line_source_close in Run.
 injection Run as Values Last;subst values last;apply declaration_close_zero.
 - exact(line_source_kind _ _ _ _ _ _ NextFrame).
 - exact(line_source_payload _ _ _ _ _ _ NextFrame).
 - exact NextZero.
Qed.
End AguaLFrontInductiveValidationLoop.
Print Assumptions AguaLFrontInductiveValidationLoop.inductive_validation_loop.
