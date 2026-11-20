(** Source state after the exact emitted line_rec cursor/want update. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 ScanTypes ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineContinue.
Local Opaque sourceLineReaders lineRecDispatchModel.
Theorem line_continue_source m s i want kind index pl position start key q t:
 LineSourceState m i want kind pl s->Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(kind<=3)%nat->
 (position<start<=List.length(frontInput m))%nat->
 lineRecContinueModel sourceLineReaders(lineSourceMember s(MemberField position key start))=(q,t)->
 LineContinuePost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)q t.
Proof.
 intros Frame Size Kind Bounds;unfold lineRecContinueModel.
 destruct(lineRecDispatchModel sourceLineReaders(lineSourceMember s(MemberField position key start)))as[signal last]eqn:Run.
 pose proof(line_fields_source m s i want kind index pl position start key signal last Frame Size Kind Bounds Run)as Post.
 destruct(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)as[|endpoint nextKind nextIndex payload];
 cbn[LineFieldPost LineContinuePost]in *.
 - subst signal;intro Model;inversion Model;reflexivity.
 - destruct Post as[Signal Saved];subst signal;intro Model;inversion Model;subst q t.
   split;[reflexivity|apply line_field_next;exact Saved].
Qed.
End AguaLFrontSourceLineContinue.
Print Assumptions AguaLFrontSourceLineContinue.line_continue_source.
