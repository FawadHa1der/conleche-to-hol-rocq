(** Constructed execution of each actual record iteration. A field carries
    its physical endpoint bounds from the real typed member parser. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubCloseComplete AguaLFrontSubRecordBody
 AguaLFrontMemberTotal AguaLFrontInputList AguaLFrontSourceSubVal AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceRecordMember AguaLFrontSourceFieldComplete.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubCloseComplete AguaLFrontSubRecordBody
 AguaLFrontMemberTotal AguaLFrontInputList AguaLFrontSourceSubVal AguaLFrontSourceMemberModel
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceRecordMember AguaLFrontSourceFieldComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordBodyComplete.
Local Opaque word byte U W subValSource memberView.
Theorem source_record_body_exists p fuel memberName bitName valueName readName s i want:
 lookup p bitName=Some exactSubBit ->lookup p readName=Some exactReadNat ->
 invoke p(exec p(Datatypes.S fuel))memberName[locals s 3%nat;locals s 4%nat]s=
 Ok(nextMemberValue(heap s)(locals s 3%nat)(locals s 4%nat),s) ->
 (forall ready a b c,heap ready=heap s ->
 invoke p(exec p(Datatypes.S fuel))valueName[a;b;c]ready=Ok([subValSource(heap s)a b c],ready)) ->
 locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->Z.of_nat i<wordModulus ->
 (List.length(bytes(heap s)243)<Datatypes.S fuel)%nat ->
 exists q t,step p(exec p(Datatypes.S fuel))(subRecordBody memberName bitName valueName readName)s=Ok(q,t).
Proof.
 intros Bit Read Member Value Cursor Want Size Index Enough.
 change(exists q t,step p(exec p(Datatypes.S fuel))
 (Seq(Call[10%nat;11%nat;4%nat;12%nat;13%nat]memberName[Var 3;Var 4])
 (subAfterMember bitName valueName readName))s=Ok(q,t)).
 cbn[step evalArgs evalE bind];rewrite Member;cbn[bind].
 rewrite Cursor,Want,member_value_view by assumption.
 fold(subMemberState s(memberView(frontInput(heap s))i want)).
 destruct(memberView(frontInput(heap s))i want)as[|position trailing|position key value]eqn:View.
 - change(exists q t,Ok(Returned subRecordError,subMemberState s MemberBad)=Ok(q,t));eauto.
 - change(exists q t,bind(step p(exec p(Datatypes.S fuel))subRecordClose(subMemberState s(MemberClose position trailing)))
   (fun result=>let '(signal,last):=result in match signal with Normal=>step p(exec p(Datatypes.S fuel))
   (subRecordField bitName valueName readName)last|_=>Ok(signal,last)end)=Ok(q,t)).
   rewrite sub_close_complete;cbn[bind];eauto.
 - change(exists q t,step p(exec p(Datatypes.S fuel))(subRecordField bitName valueName readName)
   (subMemberState s(MemberField position key value))=Ok(q,t)).
   eapply source_field_exists;[exact Bit|exact Read|exact Value|exact Size| |exact Enough].
   destruct(member_field_bounds _ _ _ _ _ _ View);lia.
Qed.
End AguaLFrontSourceRecordBodyComplete.
Print Assumptions AguaLFrontSourceRecordBodyComplete.source_record_body_exists.
