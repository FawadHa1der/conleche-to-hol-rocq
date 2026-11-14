(** Complete actual sub_rec invocation, including opening-brace rejection,
    initialized locals, full loop execution and restoration of caller locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSubRecordLoop.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSubRecordLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubRecordExecution.
Definition subRecordModel fuel value m origin kind required:=
 if (U origin<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U origin))))(W 123)then
 option_map fst(subRecordFuel fuel value
 (setLoc(setLoc(State m(localsInit[origin;kind;required]))3(add origin(W 1)))4(W 1)))else Some subRecordError.
Local Opaque word byte U W B UB add eqb.
Theorem sub_record_invoke p fuel name memberName bitName valueName readName m value s origin kind required values final:
 lookup p name=Some(exactSubRecord memberName bitName valueName readName) ->
 SubMemberContract p memberName m ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName m value ->lookup p readName=Some exactReadNat ->heap s=m ->
 invoke p(exec p fuel)name[origin;kind;required]s=Ok(values,final) ->
 subRecordModel fuel value m origin kind required=Some values /\ final=s.
Proof.
 intros Name Member Bit Value Read Heap Run;unfold invoke in Run;rewrite Name in Run;destruct fuel;[discriminate|].
 change(bind(step p(exec p fuel)(subRecordEntry memberName bitName valueName readName)
 (State(heap s)(localsInit[origin;kind;required])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final))in Run.
 rewrite Heap in Run;unfold subRecordEntry,subRecordGuard in Run;
 cbn[step evalC evalE evalCmp bind locals localsInit nth heap]in Run.
 unfold subRecordModel;destruct(U origin<?U(len8 m 243));cbn[bind andb negb]in Run|-*.
 - unfold ld8,mapResult,checked in Run;
   destruct(getZ(bytes m 243)(U origin))as[byteValue|]eqn:ReadByte;cbn[bind]in Run;[|discriminate].
   unfold getD;rewrite ReadByte;destruct(eqb(W(UB byteValue))(W 123));cbn[bind negb]in Run.
   + cbn[step evalE evalBin bind locals localsInit nth]in Run.
     set(start:=setLoc(setLoc(State m(localsInit[origin;kind;required]))3(add origin(W 1)))4(W 1))in *.
     destruct(step p(exec p fuel)(subRecordLoop memberName bitName valueName readName)start)
     as[[q last]|error]eqn:Loop;cbn[bind]in Run;[|discriminate].
     destruct(sub_record_loop p(Datatypes.S fuel)memberName bitName valueName readName m value start q last
     Member Bit Value Read eq_refl Loop)as[result[Return[Model Memory]]].
     subst q;cbn[bind retVal]in Run;inversion Run;subst;rewrite Model;cbn[option_map fst];split;[reflexivity|].
     rewrite Memory;destruct s;reflexivity.
   + rewrite sub_record_fail in Run;cbn[bind retVal]in Run;inversion Run;subst;split;[reflexivity|destruct s;reflexivity].
 - rewrite sub_record_fail in Run;cbn[bind retVal]in Run;inversion Run;subst;split;[reflexivity|destruct s;reflexivity].
Qed.
End AguaLFrontSubRecordExecution.
Print Assumptions AguaLFrontSubRecordExecution.sub_record_invoke.
