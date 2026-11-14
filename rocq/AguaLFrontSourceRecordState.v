(** Representation of the typed source record state in actual sub_rec locals.
    A successful real subPut/save preserves this representation with the
    exact source payload, seen mask, and next cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyOracle AguaLFrontRecordMasks AguaLFrontSubPayload
 AguaLFrontSubRecordSave AguaLFrontSubRecordFrame AguaLFrontSourceMemberView AguaLFrontSourceMemberModel
 AguaLFrontSourceRecordMember AguaLFrontSourceRecordMasks ScanTypes.
Import ListNotations X64Words AguaL AguaLFrontKeyOracle AguaLFrontRecordMasks AguaLFrontSubPayload
 AguaLFrontSubRecordSave AguaLFrontSubRecordFrame AguaLFrontSourceMemberView AguaLFrontSourceMemberModel
 AguaLFrontSourceRecordMember AguaLFrontSourceRecordMasks ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordState.
Record RecordState m kind required i want seen o s:Prop:={
 record_heap:heap s=m;
 record_kind:locals s 1%nat=W(Z.of_nat(keyCode kind));
 record_required:locals s 2%nat=W(Z.of_nat required);
 record_cursor:locals s 3%nat=W(Z.of_nat i);
 record_want:locals s 4%nat=W(Z.of_nat(wantCode want));
 record_seen:locals s 5%nat=W(Z.of_nat seen);
 record_payload:statePayload s=o
}.
Definition fieldState s kind position key value endpoint:=
 setLoc(setLoc(subMemberState s(MemberField position key value))16(W(Z.of_nat(recordBit kind key))))14(W(Z.of_nat endpoint)).
Theorem record_state_save fuel s t m kind required i want seen o position key value endpoint:
 RecordState m kind required i want seen o s ->(seen<32)%nat ->
 subSaveModel fuel(fieldState s kind position key value endpoint)=Some t ->
 RecordState m kind required endpoint false(Nat.lor seen(recordBit kind key))
 (subPut m(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))(W(Z.of_nat endpoint))o)t.
Proof.
 intros State SeenBound Run;destruct State as[Heap Kind Required Cursor Want Seen Payload].
 pose proof(sub_save_heap _ _ _ Run)as Memory.
 destruct(sub_save_configuration _ _ _ Run)as[NewKind NewRequired].
 destruct(sub_save_control _ _ _ Run)as[Next[NextWant NextSeen]].
 pose proof(sub_save_payload _ _ _ Run)as NextPayload.
 cbn[fieldState subMemberState setLocs encodeMember viewWords setLoc locals hd tl map Nat.eqb heap]
 in Memory,NewKind,NewRequired,Next,NextWant,NextSeen,NextPayload.
 rewrite Heap in Memory,NextPayload;rewrite Kind in NewKind;rewrite Required in NewRequired.
 rewrite Seen,mask_or_word in NextSeen by(first[exact SeenBound|apply record_bit_bound]).
 change(statePayload t=subPut m(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))(W(Z.of_nat endpoint))(statePayload s))in NextPayload.
 rewrite Payload in NextPayload;constructor;assumption.
Qed.
End AguaLFrontSourceRecordState.
Print Assumptions AguaLFrontSourceRecordState.record_state_save.
