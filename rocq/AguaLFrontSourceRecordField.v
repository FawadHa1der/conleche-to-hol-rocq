(** Direct simulation of actual field membership, duplicate, value-progress
    and payload-save branches into the typed source record transition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyOracle AguaLFrontRecordMasks AguaLFrontSubBitCode AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSubRecordSave AguaLFrontSubRecordValue AguaLFrontSubRecordField
 AguaLFrontSourceMemberView AguaLFrontSourceRecordMember AguaLFrontSourceSubVal AguaLFrontSourceSubEnd
 AguaLFrontSourceSubEndWords AguaLFrontSourceRecordMasks AguaLFrontSourceRecordState AguaLFrontSourceRecordStep.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyOracle AguaLFrontRecordMasks AguaLFrontSubBitCode AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSubRecordSave AguaLFrontSubRecordValue AguaLFrontSubRecordField
 AguaLFrontSourceMemberView AguaLFrontSourceRecordMember AguaLFrontSourceSubVal AguaLFrontSourceSubEnd
 AguaLFrontSourceSubEndWords AguaLFrontSourceRecordMasks AguaLFrontSourceRecordState AguaLFrontSourceRecordStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordField.
Definition RecordPost m kind required result q t:=match result with
 |RecordDone values=>q=Returned values
 |RecordMore endpoint seen o=>q=Normal /\RecordState m kind required endpoint false seen o t end.
Local Opaque word byte U W eqb evalBin subValSource subSaveModel.
Theorem sub_field_source fuel s t m kind required i want seen o position key value q:
 RecordState m kind required i want seen o s ->(seen<32)%nat ->
 (position<value<=List.length(frontInput m))%nat ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 subFieldModel fuel(subValSource m)(subMemberState s(MemberField position key value))=Some(q,t) ->
 RecordPost m kind required(recordFieldStep m kind position key value seen o)q t.
Proof.
 intros State SeenBound Bounds Size Run;pose proof State as Frame;
 destruct Frame as[Heap Kind Required Cursor Want Seen Payload].
 set(ready:=subMemberState s(MemberField position key value))in *.
 assert(ReadyHeap:heap ready=m)by exact Heap.
 assert(ReadyKind:locals ready 1%nat=W(Z.of_nat(keyCode kind)))by exact Kind.
 assert(ReadyKey:locals ready 12%nat=W(Z.of_nat(keyCode key)))by reflexivity.
 assert(ReadySeen:locals ready 5%nat=W(Z.of_nat seen))by exact Seen.
 unfold subFieldModel in Run;rewrite ReadyHeap,ReadyKind,ReadyKey,ReadySeen,record_bit_word in Run.
 rewrite mask_and_word in Run by(first[exact SeenBound|apply record_bit_bound]).
 change(W 0)with(W(Z.of_nat 0))in Run.
 rewrite !mask_word_eq in Run by(first[apply record_bit_bound|apply mask_land;exact SeenBound|lia]).
 unfold recordFieldStep;destruct(Nat.eqb(recordBit kind key)0);[inversion Run;reflexivity|].
 destruct(negb(Nat.eqb(Nat.land seen(recordBit kind key))0));[inversion Run;reflexivity|].
 set(endpoint:=subEnd(frontInput m)position key value).
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 assert(EndBound:(endpoint<=List.length(frontInput m))%nat)by apply sub_end_bound.
 assert(End:subValSource m
 (locals(setLoc ready 16(W(Z.of_nat(recordBit kind key))))11%nat)
 (locals(setLoc ready 16(W(Z.of_nat(recordBit kind key))))12%nat)
 (locals(setLoc ready 16(W(Z.of_nat(recordBit kind key))))13%nat)=W(Z.of_nat endpoint)).
 { change(subValSource m(W(Z.of_nat position))(W(Z.of_nat(keyCode key)))(W(Z.of_nat value))=W(Z.of_nat endpoint)).
   apply sub_end_words;lia. }
 assert(Position:locals(setLoc ready 16(W(Z.of_nat(recordBit kind key))))11%nat=W(Z.of_nat position))by reflexivity.
 unfold subValueModel in Run;rewrite End,Position in Run.
 rewrite !word_constant_value in Run by lia.
 destruct(Nat.ltb position endpoint)eqn:Progress.
 - apply Nat.ltb_lt in Progress;assert(Test:(Z.of_nat endpoint<=?Z.of_nat position)=false)by(apply Z.leb_gt;lia).
   rewrite Test in Run.
   change(option_map(fun next=>(Normal,next))(subSaveModel fuel(fieldState s kind position key value endpoint))=Some(q,t))in Run.
   destruct(subSaveModel fuel(fieldState s kind position key value endpoint))as[next|]eqn:Save;
   cbn[option_map]in Run;[|discriminate].
   injection Run as Signal Last;subst q next;split;[reflexivity|].
   apply(record_state_save fuel s t m kind required i want seen o position key value endpoint State SeenBound Save).
 - apply Nat.ltb_ge in Progress;assert(Test:(Z.of_nat endpoint<=?Z.of_nat position)=true)by(apply Z.leb_le;lia).
   rewrite Test in Run;inversion Run;reflexivity.
Qed.
End AguaLFrontSourceRecordField.
Print Assumptions AguaLFrontSourceRecordField.sub_field_source.
