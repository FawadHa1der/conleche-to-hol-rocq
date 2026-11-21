(** Actual workspace append composes its real allocator invocation and
    final checked store, deriving exact growth, readback and prefix lifetime. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontDeclMemberNatural
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontDeclMemberNatural
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkPushCode AguaLFrontInductiveWorkPushFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkPushExecution.
Local Opaque word byte U W eqb invoke exec bound add set64.
Theorem work_push_execution p fuel name allocate array s value returned final:
 lookup p name=Some(exactWorkPush array allocate)->lookup p allocate=Some(exactWorkAlloc array)->
 WorkReady(heap s)array->
 invoke p(exec p(Datatypes.S fuel))name[value]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\
 U base=U(readWord(heap s)(tier0 array)(W 0))+1/\
 U(readWord(heap final)(tier0 array)(W 0))=U base/\
 readWord(heap final)(tier0 array)base=value/\
 WorkReady(heap final)array/\WordStoreFrame[array](heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)array(readWord(heap s)(tier0 array)(W 0)).
Proof.
 intros Lookup Allocate Ready Run;unfold invoke at 1 in Run;rewrite Lookup in Run.
 cbn[exactWorkPush body exec workPushBody step evalE evalArgs bind locals localsInit nth]in Run.
 match type of Run with context[invoke ?program ?interpreter allocate[W 1]?initial]=>
 destruct(invoke program interpreter allocate[W 1]initial)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(work_alloc_ready_execution p fuel allocate array initial(W 1)values after Allocate Ready Call)
 as(Locals & base & Values & Base & Count & AfterReady & Frame & Prefix);subst values
 end.
 normalize_constants Run;rewrite Locals in Run;normalize_constants Run;cbn[heap]in Base,Count,Prefix,Frame;change(U(W 1))with 1 in Count.
 destruct(bound base(words(heap after)(tier0 array)))eqn:Bound;cbn[bind]in Run;[|discriminate].
 normalize_constants Run;normalize_constants Run.
 injection Run as Returned Final;subst returned final;cbn[heap locals setHeap].
 destruct(work_push_write(heap after)array base value(readWord(heap s)(tier0 array)(W 0))AfterReady Base Bound)
 as(Ready' & Header & Value & Frame' & Prefix').
 split;[reflexivity|exists base;split;[reflexivity|split;[exact Base|split]]].
 - rewrite Header,Count;exact(eq_sym Base).
 - split;[exact Value|split;[exact Ready'|split]].
   + exact(word_store_trans[array](heap s)(heap after)_ Frame Frame').
   + intros i Inside;rewrite(Prefix' i Inside);apply Prefix;exact Inside.
Qed.
End AguaLFrontInductiveWorkPushExecution.
Print Assumptions AguaLFrontInductiveWorkPushExecution.work_push_execution.
