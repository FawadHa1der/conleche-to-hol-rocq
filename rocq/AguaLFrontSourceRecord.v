(** Full sub_rec source-state correspondence through its opening guard and
    initialized payload frame. The typed source loop keeps all real word
    payloads, including the actual numeric sentinel and string intervals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontKeyOracle AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSubRecordLoop AguaLFrontSubRecordExecution AguaLFrontSourceSubVal AguaLFrontSourceRecordEntry
 AguaLFrontSourceMemberView AguaLFrontSourceRecordState AguaLFrontSourceRecordLoop
 AguaLFrontSourceRecordTotal AguaLFrontSourceRecordSimulation ScanCursor.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontKeyOracle AguaLFrontSourceKeyEnd AguaLFrontSourceNatListWords AguaLFrontSubPayload
 AguaLFrontSubRecordClose AguaLFrontSubRecordLoop AguaLFrontSubRecordExecution AguaLFrontSourceSubVal AguaLFrontSourceRecordEntry
 AguaLFrontSourceMemberView AguaLFrontSourceRecordState AguaLFrontSourceRecordLoop
 AguaLFrontSourceRecordTotal AguaLFrontSourceRecordSimulation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecord.
Definition sourceRecord m kind required i:=
 if Nat.ltb i(List.length(frontInput m))&&Nat.eqb(ScanCursor.byteAt(frontInput m)i)123 then
 recordSourceLoop m kind required(Datatypes.S i)true 0 emptyPayload else subRecordError.
Local Opaque word byte U W B UB add subValSource recordSourceLoop.
Theorem record_value_source m origin kind required:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->(required<32)%nat ->
 recordValue m origin(W(Z.of_nat(keyCode kind)))(W(Z.of_nat required))=
 sourceRecord m kind required(Z.to_nat(U origin)).
Proof.
 intros Size Required;set(i:=Z.to_nat(U origin)).
 assert(Index:Z.of_nat i=U origin)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Origin:origin=W(Z.of_nat i))by(rewrite Index;symmetry;apply W_U).
 assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map).
 unfold recordValue,subRecordModel,sourceRecord;fold i.
 rewrite input_length_word by exact Size;rewrite <-Index,natural_ltb,<-Length.
 rewrite <-(front_input_nth m i);fold(ScanCursor.byteAt(frontInput m)i).
 change(W 123)with(W(Z.of_nat 123));rewrite natural_words_eq by(first[apply natural_byte_bound|unfold wordModulus;lia]).
 destruct(Nat.ltb i(List.length(frontInput m))&&Nat.eqb(ScanCursor.byteAt(frontInput m)i)123)eqn:Guard;[|reflexivity].
 apply andb_true_iff in Guard as[Inside Quote];apply Nat.ltb_lt in Inside.
 rewrite Origin,natural_increment.
 set(start:=setLoc(setLoc(State m(localsInit[W(Z.of_nat i);W(Z.of_nat(keyCode kind));W(Z.of_nat required)]))
 3(W(Z.of_nat(Datatypes.S i))))4(W 1)).
 assert(Source:recordLoopValue m start=recordSourceLoop m kind required(Datatypes.S i)true 0 emptyPayload).
 { apply(sub_record_loop_value_source start m kind required(Datatypes.S i)true 0 emptyPayload).
   - constructor;reflexivity.
   - lia.
   - exact Required.
   - exact Size.
   - lia. }
 unfold recordLoopValue in Source.
 destruct(subRecordFuel(Datatypes.S(List.length(frontInput m)))(subValSource m)start)as[[values last]|];exact Source.

Qed.
End AguaLFrontSourceRecord.
Print Assumptions AguaLFrontSourceRecord.record_value_source.
