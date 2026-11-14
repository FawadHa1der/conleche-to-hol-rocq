(** One complete actual sub_rec iteration simulates the typed source step,
    including every failure/close branch and the exact continuing state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordBody
 AguaLFrontSourceSubVal AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceRecordMember AguaLFrontSourceRecordClose AguaLFrontSourceRecordStep
 AguaLFrontSourceRecordState AguaLFrontSourceRecordField.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSubPayload AguaLFrontSubRecordBody
 AguaLFrontSourceSubVal AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceMemberBounds
 AguaLFrontSourceRecordMember AguaLFrontSourceRecordClose AguaLFrontSourceRecordStep
 AguaLFrontSourceRecordState AguaLFrontSourceRecordField.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordBody.
Local Opaque word byte U W subValSource.
Theorem sub_body_source fuel s t m kind required i want seen o q:
 RecordState m kind required i want seen o s ->(seen<32)%nat ->(required<32)%nat ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 subBodyModel fuel(subValSource m)s=Some(q,t) ->
 RecordPost m kind required(recordStep m kind required i want seen o)q t.
Proof.
 intros State SeenBound RequiredBound Size Index Run;pose proof State as Frame;
 destruct Frame as[Heap Kind Required Cursor Want Seen Payload].
 rewrite(sub_body_view fuel(subValSource m)s m i want Heap Cursor Want Size Index)in Run.
 unfold recordStep;destruct(memberView(frontInput m)i want)as[|position trailing|position key value]eqn:View.
 - rewrite sub_after_bad in Run;inversion Run;reflexivity.
 - rewrite sub_after_close in Run;rewrite(sub_close_source s position trailing seen required Seen Required SeenBound RequiredBound)in Run.
   unfold closeSource in Run;destruct(trailing&&negb(Nat.eqb seen 0));[inversion Run;reflexivity|].
   destruct(negb(Nat.eqb(Nat.land seen required)required));[inversion Run;reflexivity|].
   change(Some(Returned(payloadWords(W(Z.of_nat(Datatypes.S position)))(statePayload s)),
   subMemberState s(MemberClose position trailing))=Some(q,t))in Run.
   rewrite Payload in Run;inversion Run;reflexivity.
 - rewrite sub_after_field in Run;apply(sub_field_source fuel s t m kind required i want seen o position key value q State SeenBound).
   + pose proof(member_field_bounds _ _ _ _ _ _ View);lia.
   + exact Size.
   + exact Run.
Qed.
End AguaLFrontSourceRecordBody.
Print Assumptions AguaLFrontSourceRecordBody.sub_body_source.
