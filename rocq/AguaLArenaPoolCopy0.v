(** Source-only candidate: compose actual pool_alloc0 and the embedded
    copy0 While for exact pool_copy0/Fn1314. The final heap is derived from
    the real successful invoke, at every fuel, with caller locals restored.
    cp0W reads the current heap in order; this does not assert that a new
    slice equals an original payload without a separate overlap argument.
    Termination, copied-query validity, promotion/reset and native remain open. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolAlloc0
 AguaLArenaPoolCopy0Loop AguaCheckerSourcePart041.
Import ListNotations X64Words AguaL AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolCopy0.

(** This is a statement-body theorem, not a fictitious callable loop entry.
    The real Call consumes exec fuel, then step executes the embedded While. *)
Theorem pool_copy0_body_success p fuel s signal t :
 lookup p "pool_alloc0"=Some exactPoolAlloc0 ->
 step p(exec p fuel)poolCopy0Body s=Ok(signal,t) ->
 signal=Returned[alloc0Q(heap s)] /\
 PoolAlloc0Facts(heap s)(locals s 1)[alloc0Q(heap s)]
   (alloc0Mem(heap s)(locals s 1)) /\
 heap t=cp0W(alloc0Mem(heap s)(locals s 1))(alloc0Q(heap s))
   (locals s 0)(locals s 1)(locals s 3).
Proof.
 intros Lookup Run.
 change(bind
   (bind(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)
    (fun callResult=>let '(values,mid):=callResult in
     Ok(Normal,setLocs mid[2%nat]values)))
   (fun outcome=>let '(outSignal,after):=outcome in
    match outSignal with
    | Normal=>step p(exec p fuel)(Seq copy0Loop(Return[Var 2]))after
    | _=>Ok(outSignal,after)
    end)=Ok(signal,t))in Run.
 destruct(invoke p(exec p fuel)"pool_alloc0"[locals s 1]s)
   as[[values mid]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 destruct(pool_alloc0_success p fuel "pool_alloc0" s(locals s 1)values mid Lookup Call)
   as[Locals Facts].
 pose proof(alloc0_returned _ _ _ _ Facts)as Returned;subst values.
 pose proof(alloc0_memory _ _ _ _ Facts)as Memory.
 assert(Mid:mid=State(alloc0Mem(heap s)(locals s 1))(locals s)).
 { destruct mid as[hm ls];cbn[heap locals]in Locals,Memory;subst hm ls;reflexivity. }
 subst mid;cbn[setLocs hd tl]in Run.
 set(ready:=setLoc(State(alloc0Mem(heap s)(locals s 1))(locals s))2(alloc0Q(heap s))).
 change(bind(step p(exec p fuel)copy0Loop ready)
   (fun outcome=>let '(outSignal,after):=outcome in
    match outSignal with
    | Normal=>Ok(Returned[locals after 2],after)
    | _=>Ok(outSignal,after)
    end)=Ok(signal,t))in Run.
 destruct(step p(exec p fuel)copy0Loop ready)as[[loopSignal after]|error]eqn:Loop;
 cbn[bind]in Run;[|discriminate].
 change(exec p(Datatypes.S fuel)copy0Loop ready=Ok(loopSignal,after))in Loop.
 destruct(copy0_loop_success p(Datatypes.S fuel)ready loopSignal after Loop)
   as[Signal[LoopMemory Frame]];subst loopSignal.
 injection Run as Signal State;subst signal t.
 split.
 - unfold Copy0Frame in Frame;rewrite(Frame 2%nat ltac:(discriminate)).
   unfold ready;reflexivity.
 - split;[exact Facts|].
   unfold copy0At,ready in LoopMemory.
   cbn[heap locals setLoc Nat.eqb]in LoopMemory;exact LoopMemory.
Qed.

(** Successful-call direction of pinned PromoteCopy.poolCopy0_spec'.
    The allocator facts and entire final cp0W heap are conclusions, including
    the saved-header bound derived by the actual allocator execution. *)
Theorem pool_copy0_literal_success p fuel s offset length returned final :
 lookup p "pool_copy0"=Some AguaCheckerSourceFn1314 ->
 lookup p "pool_alloc0"=Some AguaCheckerSourceFn1312 ->
 invoke p(exec p fuel)"pool_copy0"[offset;length]s=Ok(returned,final) ->
 locals final=locals s /\
 PoolAlloc0Facts(heap s)length[alloc0Q(heap s)](alloc0Mem(heap s)length) /\
 returned=[alloc0Q(heap s)] /\
 heap final=cp0W(alloc0Mem(heap s)length)(alloc0Q(heap s))offset length(W 0).
Proof.
 intros Copy Alloc Run;rewrite <-pool_copy0_literal in Copy;rewrite <-pool_alloc0_literal in Alloc.
 destruct fuel as[|fuel];[unfold invoke in Run;rewrite Copy in Run;discriminate|].
 unfold invoke in Run;rewrite Copy in Run;cbn[exactPoolCopy0 body]in Run.
 destruct(exec p(Datatypes.S fuel)poolCopy0Body(State(heap s)(localsInit[offset;length])))
   as[[signal after]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 change(step p(exec p fuel)poolCopy0Body(State(heap s)(localsInit[offset;length]))
   =Ok(signal,after))in Body.
 destruct(pool_copy0_body_success p fuel(State(heap s)(localsInit[offset;length]))
   signal after Alloc Body)as[Signal[Facts Memory]].
 rewrite Signal in Run;cbn[retVal heap locals localsInit nth]in Run,Facts,Memory.
 injection Run as Returned Final;subst returned final.
 split;[reflexivity|split;[exact Facts|split;[reflexivity|exact Memory]]].
Qed.

End AguaLArenaPoolCopy0.
Print Assumptions AguaLArenaPoolCopy0.pool_copy0_body_success.
Print Assumptions AguaLArenaPoolCopy0.pool_copy0_literal_success.
