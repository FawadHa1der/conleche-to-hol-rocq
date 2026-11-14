(** Actual sub_rec entry execution, including safe opening-byte access and
    initialization of the decreasing finite record loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLArenaHandleBitOps AguaLFrontReadNatCode AguaLFrontSubBitCode AguaLFrontSubRecordCode
 AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSourceSubVal
 AguaLFrontSourceRecordLoopComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLArenaHandleBitOps AguaLFrontReadNatCode AguaLFrontSubBitCode AguaLFrontSubRecordCode
 AguaLFrontSubRecordClose AguaLFrontSubRecordContracts AguaLFrontSourceSubVal
 AguaLFrontSourceRecordLoopComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordEntryComplete.
Local Opaque word byte U W B UB len8 eqb add subValSource.
Theorem source_record_entry_exists p fuel memberName bitName valueName readName m s:
 SubMemberContract p memberName m ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName m(subValSource m) ->lookup p readName=Some exactReadNat ->
 RecordReadersComplete p memberName valueName m ->heap s=m ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->(3*List.length(bytes m 243)+21<fuel)%nat ->
 exists values t,step p(exec p fuel)(subRecordEntry memberName bitName valueName readName)s=Ok(Returned values,t).
Proof.
 intros Member Bit Value Read Complete Heap Size Enough.
 unfold subRecordEntry,subRecordGuard;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind andb negb].
 2:{ rewrite sub_record_fail;cbn[bind];eauto. }
 apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243)as Length;rewrite Heap in Length.
 pose proof(U_range(locals s 0%nat))as Range.
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(rewrite Heap;rewrite Heap in Inside;lia))as[byteValue Byte].
 unfold ld8,mapResult,checked;rewrite Byte;cbn[bind].
 destruct(eqb(W(UB byteValue))(W 123));cbn[bind negb].
 2:{ rewrite sub_record_fail;cbn[bind];eauto. }
 cbn[step evalE evalBin bind].
 set(i:=(Z.to_nat(U(locals s 0%nat))+1)%nat).
 assert(Index:Z.of_nat i=U(locals s 0%nat)+1)by(unfold i;rewrite Nat2Z.inj_add,Z2Nat.id by lia;reflexivity).
 assert(Next:add(locals s 0%nat)(W 1)=W(Z.of_nat i)).
 { apply U_injective;rewrite add_unsigned;change(U(W 1))with 1;
   rewrite word_constant_value by(rewrite Heap in Inside;lia).
   rewrite Z.mod_small by(rewrite Heap in Inside;lia);lia. }
 set(start:=setLoc(setLoc s 3(add(locals s 0%nat)(W 1)))4(W 1)).
 destruct(source_record_loop_exists p(Datatypes.S fuel)memberName bitName valueName readName m start i true
 Member Bit Value Read Complete Heap Next eq_refl Size ltac:(rewrite Heap in Inside;lia)ltac:(lia))as[values[t Loop]].
 change(step p(exec p fuel)(subRecordLoop memberName bitName valueName readName)start=Ok(Returned values,t))in Loop.
 fold start;rewrite Loop;cbn[bind];eauto.
Qed.
End AguaLFrontSourceRecordEntryComplete.
Print Assumptions AguaLFrontSourceRecordEntryComplete.source_record_entry_exists.
