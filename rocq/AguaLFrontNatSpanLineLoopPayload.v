(** Complete actual line loop preserves the retained typed source payload relation through every field and closing branch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecIteration
 AguaLFrontLineRecLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceObjectPrefix AguaLFrontSourceDeclLoop AguaLFrontSourceSubEnd AguaLFrontSourceLineState
 AguaLFrontSourceLineClose AguaLFrontSourceLineMember AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineResultPayload AguaLFrontNatSpanLineContinuePayload
 AguaLFrontSourceLineBounds AguaLFrontSourceLineContinue ScanTypes ScanCursorResult ScanCursorLineControl ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecIteration
 AguaLFrontLineRecLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceObjectPrefix AguaLFrontSourceDeclLoop AguaLFrontSourceSubEnd AguaLFrontSourceLineState
 AguaLFrontSourceLineClose AguaLFrontSourceLineMember AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineResultPayload AguaLFrontNatSpanLineContinuePayload
 AguaLFrontSourceLineBounds AguaLFrontSourceLineContinue ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineLoopPayload.
Local Opaque word byte U W sourceLineReaders lineRecContinueModel.
Theorem natspan_line_loop_payload m count:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 forall s i want kind index pl values last,
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->Z.of_nat i<wordModulus->(kind<=3)%nat->
 lineRecFuel count sourceLineReaders s=Some(values,last)->
 NatSpanResultPayload m(ScanCursorLineControl.scanLoop ScanCursorPayload.readers(frontInput m)i want kind index pl)values.
Proof.
 intro Size;induction count as[|count IH];intros s i want kind index pl values last Payload Frame Index Kind Run;[discriminate|].
 rewrite <-natspan_result_option_payload,line_member.
 cbn[lineRecFuel]in Run;rewrite(line_iteration_view sourceLineReaders s m i want kind pl Frame Size Index)in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key start]eqn:View.
 - rewrite line_source_bad in Run;inversion Run;exact I.
 - rewrite line_source_close in Run;inversion Run;subst values last.
   cbn[finishLineComplete];rewrite natspan_result_option_payload.
   apply natspan_line_close_payload;[exact Payload|exact(line_source_kind _ _ _ _ _ _ Frame)|exact(line_source_payload _ _ _ _ _ _ Frame)|exact Kind].
 - rewrite line_source_field in Run;rewrite line_field_equation.
   destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Start Bound]].
   destruct(lineRecContinueModel sourceLineReaders(lineSourceMember s(MemberField position key start)))as[q t]eqn:Step.
   pose proof(line_continue_source m s i want kind index pl position start key q t Frame Size Kind ltac:(lia)Step)as Post.
   pose proof(natspan_line_continue_payload m s i want kind index pl position start key q t Payload Frame Size Kind ltac:(lia)Step)as NextPayload.
   destruct(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)
   as[|endpoint nextKind nextIndex payload]eqn:SourceStep.
   + cbn[LineContinuePost]in Post;subst q;inversion Run;exact I.
   + destruct Post as[Signal NextFrame];subst q.
     destruct(line_field_bounds(frontInput m)position key start kind index pl endpoint nextKind nextIndex payload
      ltac:(lia)Kind SourceStep)as[Endpoint KindBound].
     rewrite natspan_result_option_payload;apply(IH t endpoint false nextKind nextIndex payload values last NextPayload NextFrame);try assumption.
     assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map);lia.
Qed.
End AguaLFrontNatSpanLineLoopPayload.
Print Assumptions AguaLFrontNatSpanLineLoopPayload.natspan_line_loop_payload.
