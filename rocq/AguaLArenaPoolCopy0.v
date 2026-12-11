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
 (** Generic opaque cuts keep concrete allocator values outside the
     operational eliminations. Error and non-Normal branches are retained. *)
 assert(CallSeq:forall p0 k0 st tail sig fin,
   step p0 k0(Seq(Call[2%nat]"pool_alloc0"[Var 1])tail)st=Ok(sig,fin) ->
   exists vs mid,
    invoke p0 k0 "pool_alloc0"[locals st 1]st=Ok(vs,mid) /\
    step p0 k0 tail(setLocs mid[2%nat]vs)=Ok(sig,fin)).
 { abstract(
    intros p0 k0 st tail sig fin Run0;
    change(bind
      (bind(invoke p0 k0 "pool_alloc0"[locals st 1]st)
       (fun callResult=>let '(values,mid):=callResult in
        Ok(Normal,setLocs mid[2%nat]values)))
      (fun outcome=>let '(outSignal,after):=outcome in
       match outSignal with
       | Normal=>step p0 k0 tail after
       | _=>Ok(outSignal,after)
       end)=Ok(sig,fin))in Run0;
    destruct(invoke p0 k0 "pool_alloc0"[locals st 1]st)
      as[[vs mid]|error]eqn:Call0;cbn[bind]in Run0;[|discriminate];
    exists vs,mid;split;[reflexivity|exact Run0]). }
 assert(LoopSeq:forall p0 k0 st loop sig fin,
   step p0 k0(Seq loop(Return[Var 2]))st=Ok(sig,fin) ->
   exists loopSignal after,
    step p0 k0 loop st=Ok(loopSignal,after) /\
    (match loopSignal with
     | Normal=>Ok(Returned[locals after 2],after)
     | _=>Ok(loopSignal,after)
     end)=Ok(sig,fin)).
 { abstract(
    intros p0 k0 st loop sig fin Run0;
    change(bind(step p0 k0 loop st)
      (fun outcome=>let '(outSignal,after):=outcome in
       match outSignal with
       | Normal=>Ok(Returned[locals after 2],after)
       | _=>Ok(outSignal,after)
       end)=Ok(sig,fin))in Run0;
    destruct(step p0 k0 loop st)as[[loopSignal after]|error]eqn:Loop0;
    cbn[bind]in Run0;[|discriminate];
    exists loopSignal,after;split;[reflexivity|exact Run0]). }
 assert(ReadyFrame:forall mid q after,
   Copy0Frame(setLocs mid[2%nat][q])after -> locals after 2=q).
 { abstract(intros mid q after Frame0;
    unfold Copy0Frame in Frame0;rewrite(Frame0 2%nat ltac:(discriminate));
    reflexivity). }
 assert(ReadyModel:forall mid q,
   copy0At(setLocs mid[2%nat][q])=
   cp0W(heap mid)q(locals mid 0)(locals mid 1)(locals mid 3)).
 { abstract(intros mid q;reflexivity). }
 intros Lookup Run.
 destruct(CallSeq p(exec p fuel)s(Seq copy0Loop(Return[Var 2]))signal t Run)
   as[values[mid[Call Tail]]].
 destruct(pool_alloc0_success p fuel "pool_alloc0" s(locals s 1)values mid Lookup Call)
   as[Locals Facts].
 pose proof(alloc0_returned _ _ _ _ Facts)as Returned.
 pose proof(alloc0_memory _ _ _ _ Facts)as Memory.
 destruct(LoopSeq p(exec p fuel)(setLocs mid[2%nat]values)copy0Loop signal t Tail)
   as[loopSignal[after[Loop Return]]].
 assert(LoopExec:exec p(Datatypes.S fuel)copy0Loop(setLocs mid[2%nat]values)
   =Ok(loopSignal,after)).
 { rewrite exec_unroll;exact Loop. }
 destruct(copy0_loop_success p(Datatypes.S fuel)(setLocs mid[2%nat]values)
   loopSignal after LoopExec)as[Signal[LoopMemory Frame]].
 subst loopSignal;injection Return as Signal State;subst signal t.
 rewrite Returned in Frame,LoopMemory,Facts.
 rewrite Memory in Facts.
 split.
 - rewrite(ReadyFrame _ _ _ Frame);reflexivity.
 - split;[exact Facts|].
   rewrite ReadyModel in LoopMemory;rewrite Memory,Locals in LoopMemory.
   exact LoopMemory.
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
