(** Complete actual line_rec loop endpoint simulation into direct source
    control with all concrete payload parsers. Typed source values are
    threaded through every branch; their machine hydration is separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecIteration
 AguaLFrontLineRecLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceObjectPrefix AguaLFrontSourceDeclLoop AguaLFrontSourceSubEnd AguaLFrontSourceLineState
 AguaLFrontSourceLineClose AguaLFrontSourceLineMember AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontSourceLineBounds AguaLFrontSourceLineContinue ScanTypes ScanCursorResult ScanCursorLineControl ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecCode AguaLFrontLineRecIteration
 AguaLFrontLineRecLoop AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceObjectPrefix AguaLFrontSourceDeclLoop AguaLFrontSourceSubEnd AguaLFrontSourceLineState
 AguaLFrontSourceLineClose AguaLFrontSourceLineMember AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontSourceLineBounds AguaLFrontSourceLineContinue ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineLoop.
Local Opaque word byte U W sourceLineReaders lineRecContinueModel.
Theorem line_loop_source m count:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 forall s i want kind index pl values last,
 LineSourceState m i want kind pl s->Z.of_nat i<wordModulus->(kind<=3)%nat->
 lineRecFuel count sourceLineReaders s=Some(values,last)->
 hd(W 0)values=W(Z.of_nat(readerEnd(ScanCursorLineControl.scanLoop ScanCursorPayload.readers(frontInput m)i want kind index pl))).
Proof.
 intro Size;induction count as[|count IH];intros s i want kind index pl values last Frame Index Kind Run;[discriminate|].
 rewrite <-result_option_end,line_member.
 cbn[lineRecFuel]in Run;rewrite(line_iteration_view sourceLineReaders s m i want kind pl Frame Size Index)in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key start]eqn:View.
 - rewrite line_source_bad in Run;inversion Run;reflexivity.
 - rewrite line_source_close in Run;inversion Run;subst values last.
   cbn[finishLineComplete];rewrite result_option_end.
   apply line_close_source;[exact(line_source_kind _ _ _ _ _ _ Frame)|exact(line_source_payload _ _ _ _ _ _ Frame)|exact Kind].
 - rewrite line_source_field in Run;rewrite line_field_equation.
   destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Start Bound]].
   destruct(lineRecContinueModel sourceLineReaders(lineSourceMember s(MemberField position key start)))as[q t]eqn:Step.
   pose proof(line_continue_source m s i want kind index pl position start key q t Frame Size Kind ltac:(lia)Step)as Post.
   destruct(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)
   as[|endpoint nextKind nextIndex payload]eqn:SourceStep.
   + cbn[LineContinuePost]in Post;subst q;inversion Run;reflexivity.
   + destruct Post as[Signal NextFrame];subst q.
     destruct(line_field_bounds(frontInput m)position key start kind index pl endpoint nextKind nextIndex payload
      ltac:(lia)Kind SourceStep)as[Endpoint KindBound].
     rewrite result_option_end;apply(IH t endpoint false nextKind nextIndex payload values last NextFrame);try assumption.
     assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map);lia.
Qed.
End AguaLFrontSourceLineLoop.
Print Assumptions AguaLFrontSourceLineLoop.line_loop_source.
