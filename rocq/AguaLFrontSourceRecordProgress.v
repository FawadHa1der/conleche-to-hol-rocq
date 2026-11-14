(** Each continuing actual record iteration strictly advances within the
    input. This is derived from real member/value readers and slot frames,
    rather than supplied as a loop certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubVal AguaLFrontSourceSubEnd AguaLFrontSourceSubEndWords
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceMemberModel AguaLFrontSourceRecordMember AguaLFrontSubRecordBody
 AguaLFrontSubRecordField AguaLFrontSubRecordFrame.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubVal AguaLFrontSourceSubEnd AguaLFrontSourceSubEndWords
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceMemberModel AguaLFrontSourceRecordMember AguaLFrontSubRecordBody
 AguaLFrontSubRecordField AguaLFrontSubRecordFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordProgress.
Local Opaque subValSource.
Theorem sub_body_source_progress fuel s m i want t:
 heap s=m ->locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 subBodyModel fuel(subValSource m)s=Some(Normal,t) ->
 exists endpoint,(i<endpoint<=List.length(frontInput m))%nat /\
 locals t 3%nat=W(Z.of_nat endpoint) /\ locals t 4%nat=W 0 /\ heap t=m /\
 locals t 1%nat=locals s 1%nat /\ locals t 2%nat=locals s 2%nat.
Proof.
 intros Heap Cursor Want Size Index Run;rewrite(sub_body_view fuel(subValSource m)s m i want Heap Cursor Want Size Index)in Run.
 destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - rewrite sub_after_bad in Run;discriminate.
 - rewrite sub_after_close in Run;discriminate.
 - rewrite sub_after_field in Run.
 destruct(sub_field_normal _ _ _ _ Run)as[Progress[Next[NextWant[NextHeap[Kind Required]]]]].
 cbn[subMemberState setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb heap]in Progress,Next,NextWant,NextHeap,Kind,Required.
 destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Value Bound]].
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply map_length).
 rewrite(sub_end_unsigned m position key value Size ltac:(lia)ltac:(lia))in Progress.
 rewrite word_constant_value in Progress by lia.
 rewrite(sub_end_words m position key value ltac:(lia)ltac:(lia))in Next.
 exists(subEnd(frontInput m)position key value);split.
 + pose proof(sub_end_bound(frontInput m)position key value);lia.
 + repeat split;assumption||congruence.
Qed.
End AguaLFrontSourceRecordProgress.
Print Assumptions AguaLFrontSourceRecordProgress.sub_body_source_progress.
