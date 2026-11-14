(** Full actual record invocation exists at a finite input-sized depth and
    returns the canonical source record value, with caller state restored. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordContracts AguaLFrontSubRecordExecution
 AguaLFrontSourceSubVal AguaLFrontSourceRecordEntry AguaLFrontSourceRecordLoopComplete
 AguaLFrontSourceRecordEntryComplete.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordContracts AguaLFrontSubRecordExecution
 AguaLFrontSourceSubVal AguaLFrontSourceRecordEntry AguaLFrontSourceRecordLoopComplete
 AguaLFrontSourceRecordEntryComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordInvocationComplete.
Local Opaque word byte U W subValSource recordValue.
Theorem source_record_exists p fuel name memberName bitName valueName readName s origin kind required:
 lookup p name=Some(exactSubRecord memberName bitName valueName readName) ->
 SubMemberContract p memberName(heap s) ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName(heap s)(subValSource(heap s)) ->lookup p readName=Some exactReadNat ->
 RecordReadersComplete p memberName valueName(heap s) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->(3*List.length(bytes(heap s)243)+22<fuel)%nat ->
 exists values final,invoke p(exec p fuel)name[origin;kind;required]s=Ok(values,final).
Proof.
 intros Name Member Bit Value Read Complete Size Enough;destruct fuel as[|fuel];[lia|].
 destruct(source_record_entry_exists p fuel memberName bitName valueName readName(heap s)
 (State(heap s)(localsInit[origin;kind;required]))Member Bit Value Read Complete eq_refl Size ltac:(lia))as[values[t Body]].
 unfold invoke;rewrite Name.
 change(exists values final,bind(step p(exec p fuel)(subRecordEntry memberName bitName valueName readName)
 (State(heap s)(localsInit[origin;kind;required])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok(values,final)).
 rewrite Body;cbn[bind retVal];eauto.
Qed.
Theorem source_record_complete p fuel name memberName bitName valueName readName s origin kind required:
 lookup p name=Some(exactSubRecord memberName bitName valueName readName) ->
 SubMemberContract p memberName(heap s) ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName(heap s)(subValSource(heap s)) ->lookup p readName=Some exactReadNat ->
 RecordReadersComplete p memberName valueName(heap s) ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->(3*List.length(bytes(heap s)243)+22<fuel)%nat ->
 invoke p(exec p fuel)name[origin;kind;required]s=Ok(recordValue(heap s)origin kind required,s).
Proof.
 intros Name Member Bit Value Read Complete Size Enough.
 destruct(source_record_exists p fuel name memberName bitName valueName readName s origin kind required
 Name Member Bit Value Read Complete Size Enough)as[values[final Run]].
 destruct(sub_record_invoke p fuel name memberName bitName valueName readName(heap s)(subValSource(heap s))
 s origin kind required values final Name Member Bit Value Read eq_refl Run)as[Model Final].
 pose proof(sub_record_entry_value fuel(heap s)origin kind required values Size Model)as Values;subst;exact Run.
Qed.
End AguaLFrontSourceRecordInvocationComplete.
Print Assumptions AguaLFrontSourceRecordInvocationComplete.source_record_complete.
