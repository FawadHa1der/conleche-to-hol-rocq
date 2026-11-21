(** Exact original field allocation derives the selected allocator call,
    physical header growth, block ownership and earlier-allocation lifetime. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkReady AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldAllocCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldAllocExecution.
Local Opaque U W eqb exec invoke.
Theorem ind_field_alloc_execution p fuel name recordsName listsName s kind size returned final:
 lookup p name=Some(exactIndFieldAlloc recordsName listsName)->
 lookup p recordsName=Some(exactWorkAlloc 70)->lookup p listsName=Some(exactWorkAlloc 71)->
 WorkReady(heap s)(indFieldAllocArray kind)->
 invoke p(exec p(Datatypes.S fuel))name[kind;size]s=Ok(returned,final)->
 locals final=locals s/\exists base,returned=[base]/\
 U base=U(readWord(heap s)(tier0(indFieldAllocArray kind))(W 0))+1/\
 U(readWord(heap final)(tier0(indFieldAllocArray kind))(W 0))=
 U(readWord(heap s)(tier0(indFieldAllocArray kind))(W 0))+U size/\
 WorkReady(heap final)(indFieldAllocArray kind)/\WorkBlock(heap final)(indFieldAllocArray kind)base size/\
 WordStoreFrame[indFieldAllocArray kind](heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)(indFieldAllocArray kind)(readWord(heap s)(tier0(indFieldAllocArray kind))(W 0)).
Proof.
 intros Code Records Lists Ready Run;unfold invoke at 1 in Run;rewrite Code in Run.
 cbn[exactIndFieldAlloc body exec indFieldAllocBody step evalC evalE evalCmp evalArgs bind locals localsInit nth]in Run.
 unfold indFieldAllocArray in *;destruct(eqb kind(W 3))eqn:Kind;cbn[bind step evalE evalArgs]in Run.
 all:match type of Run with
 |context[invoke ?program ?interpreter ?allocate [?amount] ?ready]=>
 change interpreter with(exec p fuel)in Run;
 destruct(invoke p(exec p fuel)allocate[amount]ready)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
 destruct(work_alloc_ready_execution p fuel allocate _ ready amount values after ltac:(first[exact Records|exact Lists])Ready Call)
 as[AfterLocals[base[Values[Base[Header[AfterReady[Frame Prefix]]]]]]];subst values
 end.
 all:cbn[setLocs hd tl step evalE evalArgs bind locals setLoc Nat.eqb retVal heap]in Run;
 injection Run as Returned Final;subst returned final;split;[reflexivity|exists base].
 all:split;[reflexivity|];split;[exact Base|];split;[exact Header|];split;[exact AfterReady|];split.
 all:try(solve[eapply work_block_allocated;[exact Base|exact Header]]).
 all:split;assumption.
Qed.
End AguaLFrontInductiveFieldAllocExecution.
Print Assumptions AguaLFrontInductiveFieldAllocExecution.ind_field_alloc_execution.
