(** Completion of one actual record iteration with a remaining-input budget.
    The typed source member locates the value strictly after the current
    cursor, discharging the concrete numeric fallback's fuel requirement. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubVal AguaLFrontSourceSubEnd AguaLFrontSourceSubEndWords
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceMemberModel AguaLFrontSourceRecordMember AguaLFrontSubRecordBody
 AguaLFrontSubRecordStepTotal.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontKeyOracle
 AguaLFrontSourceSubVal AguaLFrontSourceSubEnd AguaLFrontSourceSubEndWords
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceMemberModel AguaLFrontSourceRecordMember AguaLFrontSubRecordBody
 AguaLFrontSubRecordStepTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordStepTotal.
Local Opaque subValSource.
Theorem sub_body_source_complete fuel s m i want:
 heap s=m ->locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 (List.length(frontInput m)-i<=fuel)%nat ->
 exists q t,subBodyModel fuel(subValSource m)s=Some(q,t).
Proof.
 intros Heap Cursor Want Size Index Enough;rewrite(sub_body_view fuel(subValSource m)s m i want Heap Cursor Want Size Index).
 destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - rewrite sub_after_bad;eauto.
 - rewrite sub_after_close;eauto.
 - rewrite sub_after_field;apply sub_field_complete.
   destruct(member_field_bounds _ _ _ _ _ _ View)as[Position[Value Bound]].
   assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
   unfold valueBudget;cbn[subMemberState setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb heap].
   rewrite(sub_end_unsigned m position key value Size ltac:(lia)ltac:(lia)).
   rewrite !word_constant_value by lia;intro Progress.
   rewrite Z2Nat.inj_sub by lia;rewrite !Nat2Z.id.
   pose proof(sub_end_bound(frontInput m)position key value);lia.
Qed.
End AguaLFrontSourceRecordStepTotal.
Print Assumptions AguaLFrontSourceRecordStepTotal.sub_body_source_complete.
