(** Full actual sub_rec has a finite input-sized model result. Successful
    invocations therefore have a canonical result independent of evaluator
    fuel, while retaining real sentinel and malformed-input behavior. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSourceSubVal AguaLFrontSourceMemberView AguaLFrontSubRecordLoop AguaLFrontSubRecordClose
 AguaLFrontSubRecordExecution AguaLFrontSubRecordResult AguaLFrontSourceRecordTotal.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice
 AguaLFrontSourceSubVal AguaLFrontSourceMemberView AguaLFrontSubRecordLoop AguaLFrontSubRecordClose
 AguaLFrontSubRecordExecution AguaLFrontSubRecordResult AguaLFrontSourceRecordTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordEntry.
Local Opaque word byte U W B UB subValSource subRecordFuel.
Theorem sub_record_entry_complete m origin kind required:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->exists values,
 subRecordModel(Datatypes.S(List.length(frontInput m)))(subValSource m)m origin kind required=Some values.
Proof.
 intro Size;unfold subRecordModel.
 destruct((U origin<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U origin))))(W 123))eqn:Guard;[|eauto].
 apply andb_true_iff in Guard as[Inside Quote];apply Z.ltb_lt in Inside.
 rewrite input_length_word in Inside by exact Size.
 set(i:=(Z.to_nat(U origin)+1)%nat).
 assert(Index:Z.of_nat i=U origin+1)by(unfold i;rewrite Nat2Z.inj_add,Z2Nat.id by apply(U_range _);reflexivity).
 assert(Next:add origin(W 1)=W(Z.of_nat i)).
 { apply U_injective;rewrite add_unsigned;change(U(W 1))with 1;
   rewrite word_constant_value by(pose proof(U_range origin);lia).
   rewrite Z.mod_small by(pose proof(U_range origin);lia);lia. }
 set(start:=setLoc(setLoc(State m(localsInit[origin;kind;required]))3(add origin(W 1)))4(W 1)).
 destruct(sub_record_source_complete(Datatypes.S(List.length(frontInput m)))start m i true
 eq_refl Next eq_refl Size ltac:(lia)ltac:(lia))as[values[last Run]].
 fold start;rewrite Run;eexists;reflexivity.
Qed.
Definition recordValue m origin kind required:=
 match subRecordModel(Datatypes.S(List.length(frontInput m)))(subValSource m)m origin kind required with
 |Some values=>values|None=>subRecordError end.
Theorem sub_record_entry_value fuel m origin kind required values:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 subRecordModel fuel(subValSource m)m origin kind required=Some values ->
 values=recordValue m origin kind required.
Proof.
 intros Size Run;destruct(sub_record_entry_complete m origin kind required Size)as[canonical Complete].
 pose proof(sub_record_model_unique _ _ _ _ _ _ _ _ _ Run Complete)as Same.
 unfold recordValue;rewrite Complete;exact Same.
Qed.
Theorem record_value_model m origin kind required:
 Z.of_nat(List.length(bytes m 243))<wordModulus ->
 subRecordModel(Datatypes.S(List.length(frontInput m)))(subValSource m)m origin kind required=
 Some(recordValue m origin kind required).
Proof.
 intro Size;destruct(sub_record_entry_complete m origin kind required Size)as[canonical Complete].
 unfold recordValue;rewrite Complete;reflexivity.
Qed.
End AguaLFrontSourceRecordEntry.
Print Assumptions AguaLFrontSourceRecordEntry.sub_record_entry_complete.
Print Assumptions AguaLFrontSourceRecordEntry.sub_record_entry_value.
