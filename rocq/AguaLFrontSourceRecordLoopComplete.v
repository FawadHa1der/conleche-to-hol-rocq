(** Finite execution of the real sub_rec while loop. Each continuing field
    strictly consumes input; helper fuel is reserved at every reached call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordContracts AguaLFrontSubRecordBody AguaLFrontSubRecordLoop
 AguaLFrontMemberTotal AguaLFrontInputList AguaLFrontSourceSubVal AguaLFrontSourceMemberView
 AguaLFrontSourceRecordProgress AguaLFrontSourceRecordBodyComplete.
Import ListNotations X64Words AguaL AguaLFrontReadNatCode AguaLFrontSubBitCode
 AguaLFrontSubRecordCode AguaLFrontSubRecordContracts AguaLFrontSubRecordBody AguaLFrontSubRecordLoop
 AguaLFrontMemberTotal AguaLFrontInputList AguaLFrontSourceSubVal AguaLFrontSourceMemberView
 AguaLFrontSourceRecordProgress AguaLFrontSourceRecordBodyComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordLoopComplete.
Definition RecordReadersComplete p memberName valueName m :=
 (forall fuel s index want,heap s=m ->(List.length(bytes m 243)+2<fuel)%nat ->
 invoke p(exec p fuel)memberName[index;want]s=Ok(nextMemberValue m index want,s)) /\
 (forall fuel s position key value,heap s=m ->(2*List.length(bytes m 243)+17<fuel)%nat ->
 invoke p(exec p fuel)valueName[position;key;value]s=Ok([subValSource m position key value],s)).
Local Opaque word byte U W eqb subValSource.
Theorem source_record_loop_exists p fuel memberName bitName valueName readName m s i want:
 SubMemberContract p memberName m ->lookup p bitName=Some exactSubBit ->
 SubValueContract p valueName m(subValSource m) ->lookup p readName=Some exactReadNat ->
 RecordReadersComplete p memberName valueName m ->
 heap s=m ->locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 (2*List.length(bytes m 243)+(List.length(bytes m 243)-i)+19<fuel)%nat ->
 exists values t,exec p fuel(subRecordLoop memberName bitName valueName readName)s=Ok(Returned values,t).
Proof.
 intros Member Bit Value Read [MemberDone ValueDone];revert s i want.
 induction fuel as[|fuel IH];intros s i want Heap Cursor Want Size Index Enough;[lia|].
 destruct fuel as[|fuel];[lia|].
 assert(ActualMember:invoke p(exec p(Datatypes.S fuel))memberName[locals s 3%nat;locals s 4%nat]s=
 Ok(nextMemberValue(heap s)(locals s 3%nat)(locals s 4%nat),s)).
 { rewrite Heap;apply MemberDone;[exact Heap|lia]. }
 assert(ActualValue:forall ready a b c,heap ready=heap s ->
 invoke p(exec p(Datatypes.S fuel))valueName[a;b;c]ready=Ok([subValSource(heap s)a b c],ready)).
 { intros ready a b c Memory;rewrite Heap in Memory|-*;apply ValueDone;[exact Memory|lia]. }
 destruct(source_record_body_exists p fuel memberName bitName valueName readName s i want Bit Read
 ActualMember ActualValue Cursor Want ltac:(rewrite Heap;exact Size)Index ltac:(rewrite Heap;lia))as[q[t Body]].
 destruct(sub_record_body p(Datatypes.S fuel)memberName bitName valueName readName m(subValSource m)s q t
 Member Bit Value Read Heap Body)as[Model Memory].
 change(exists values final,step p(exec p(Datatypes.S fuel))
 (subRecordLoop memberName bitName valueName readName)s=Ok(Returned values,final)).
 unfold subRecordLoop;cbn[step evalC evalE evalCmp bind];rewrite eqb_refl;cbn[bind];rewrite Body;cbn[bind].
 destruct q.
 - destruct(sub_body_source_progress(Datatypes.S fuel)s m i want t Heap Cursor Want Size Index Model)
   as[endpoint[Progress[Next[NextWant[NextHeap Configuration]]]]].
   assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply map_length).
   apply(IH t endpoint false NextHeap Next NextWant Size);lia.
 - exfalso;exact(sub_body_not_broke(Datatypes.S fuel)(subValSource m)s Broke t Model eq_refl).
 - eauto.
Qed.
End AguaLFrontSourceRecordLoopComplete.
Print Assumptions AguaLFrontSourceRecordLoopComplete.source_record_loop_exists.
