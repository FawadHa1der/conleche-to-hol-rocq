(** The emitted cursor/want update preserves every proven payload word. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineFieldsPayload ScanTypes ScanCursorPayload.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecDispatch AguaLFrontLineRecIteration
 AguaLFrontSourceMemberView AguaLFrontSourceLineState AguaLFrontSourceLineField AguaLFrontSourceLineFields
 AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineFieldsPayload ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineContinuePayload.
Lemma natspan_line_next_payload m index pl s:NatSpanPayloadState m index pl s->NatSpanPayloadState m index pl(lineRecNext s).
Proof. exact(fun H=>H). Qed.
Local Opaque sourceLineReaders lineRecDispatchModel.
Theorem natspan_line_continue_payload m s i want kind index pl position start key q t:
 NatSpanPayloadState m index pl s->LineSourceState m i want kind pl s->
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->(kind<=3)%nat->
 (position<start<=List.length(frontInput m))%nat->
 lineRecContinueModel sourceLineReaders(lineSourceMember s(MemberField position key start))=(q,t)->
 NatSpanPayloadPost m(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)t.
Proof.
 intros Payload Frame Size Kind Bounds;unfold lineRecContinueModel.
 destruct(lineRecDispatchModel sourceLineReaders(lineSourceMember s(MemberField position key start)))as[signal last]eqn:Run.
 pose proof(line_fields_source m s i want kind index pl position start key signal last Frame Size Kind Bounds Run)as Post.
 pose proof(natspan_line_fields_payload m s i want kind index pl position start key signal last Payload Frame Size Kind Bounds Run)as Values.
 destruct(lineSourceField ScanCursorPayload.readers(frontInput m)position key start kind index pl)as[|endpoint nextKind nextIndex payload];
 cbn[LineFieldPost NatSpanPayloadPost]in *.
 - intro Model;exact I.
 - destruct Post as[Signal Saved];subst signal;intro Model;injection Model as Flow State;subst q t.
   apply natspan_line_next_payload;exact Values.
Qed.
End AguaLFrontNatSpanLineContinuePayload.
Print Assumptions AguaLFrontNatSpanLineContinuePayload.natspan_line_continue_payload.
