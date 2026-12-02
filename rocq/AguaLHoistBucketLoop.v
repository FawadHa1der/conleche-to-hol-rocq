(** The original finite bucket loop repeatedly executes the exact physical
    append transformer. Its successful recursion supplies the trace. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLHoistBucketMemory AguaLHoistBucketAppend AguaLHoistBucketAction AguaLRuntimeSequenceControl AguaLRuntimeSelectedReturn.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLHoistBucketMemory
 AguaLRuntimeSequenceControl AguaLRuntimeSelectedReturn.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBucketLoop.
Definition tail selfName:=Seq(Call[7%nat]selfName[Var 0;Var 1;Var 2;Var 3;Var 4;Binary BAdd(Var 5)(Const(W 1))])(Return[Var 7]).
Definition body selfName:=Seq(Ite(Compare Ule(Var 1)(Var 5))(Return[Const(W 0)])Skip)
 (Seq(Assign 6(Ld64 200(Binary BAdd(Var 0)(Var 5))))
 (Seq(Ite(Compare Ne(Var 6)(Const(W 0)))AguaLHoistBucketAppend.body Skip)(tail selfName))).
Definition exactLoop selfName:=FunDecl 6 8(body selfName).
Inductive BucketRun target count heads tails next:word->mem->mem->Prop:=
 |done index m:U count<=U index->BucketRun target count heads tails next index m m
 |step_next index before after:U index<U count->
  BucketRun target count heads tails next(add index(W 1))(bucketMemory before target heads tails next index)after->
  BucketRun target count heads tails next index before after.
Local Opaque U W add eqb readWord AguaLHoistBucketAppend.body AguaLHoistBucketAction.body.
Theorem execution p fuel name target count heads tails next index s values final:
 lookup p name=Some(exactLoop name)->
 invoke p(exec p fuel)name[target;count;heads;tails;next;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\BucketRun target count heads tails next index(heap s)(heap final).
Proof.
 revert target count heads tails next index s values final;induction fuel as[|fuel IH];
 intros target count heads tails next index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - destruct(@invoke_body p(exec p(Datatypes.S fuel))name(exactLoop name)[target;count;heads;tails;next;index]s values final Lookup Run)
    as[signal[last[Body[Values Final]]]].
   change(step p(exec p fuel)(body name)(State(heap s)(localsInit[target;count;heads;tails;next;index]))=Ok(signal,last))in Body.
   unfold body in Body;destruct(U count<=?U index)eqn:Done.
   + destruct(runtime_immediate_return p(exec p fuel)(Compare Ule(Var 1)(Var 5))[Const(W 0)]_
      (State(heap s)(localsInit[target;count;heads;tails;next;index]))[W 0]signal last
      ltac:(cbn[evalC evalE evalCmp bind locals localsInit nth];rewrite Done;reflexivity)eq_refl Body)as[Signal Last].
     subst signal last final;cbn[retVal heap]in Values|-*;split;[exact Values|split;[reflexivity|constructor;apply Z.leb_le;exact Done]].
   + pose proof(runtime_skip_branch p(exec p fuel)(Compare Ule(Var 1)(Var 5))(Return[Const(W 0)])_
      (State(heap s)(localsInit[target;count;heads;tails;next;index]))signal last
      ltac:(cbn[evalC evalE evalCmp bind locals localsInit nth];rewrite Done;reflexivity)Body)as Tail.
     rewrite <-runtime_sequence_associate in Tail.
     change(step p(exec p fuel)(Seq AguaLHoistBucketAction.body(tail name))
      (State(heap s)(localsInit[target;count;heads;tails;next;index]))=Ok(signal,last))in Tail.
     cbn[step]in Tail.
     destruct(step p(exec p fuel)AguaLHoistBucketAction.body(State(heap s)(localsInit[target;count;heads;tails;next;index])))
      as[[actionSignal middle]|error]eqn:Action;cbn[bind]in Tail;[|discriminate].
     destruct(AguaLHoistBucketAction.execution p(exec p fuel)(State(heap s)(localsInit[target;count;heads;tails;next;index]))actionSignal middle Action)
      as[Normal[Heap Locals]];subst actionSignal;cbn[bind]in Tail.
     cbn[heap locals localsInit nth]in Heap.
     unfold tail in Tail.
     destruct(runtime_call_sequence p(exec p fuel)[7%nat]name[Var 0;Var 1;Var 2;Var 3;Var 4;Binary BAdd(Var 5)(Const(W 1))]
      (Return[Var 7])middle[target;count;heads;tails;next;add index(W 1)]signal last
      ltac:(cbn[evalArgs evalE evalBin bind];rewrite(Locals 0%nat ltac:(lia)),(Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),
       (Locals 3%nat ltac:(lia)),(Locals 4%nat ltac:(lia)),(Locals 5%nat ltac:(lia));reflexivity)Tail)
      as[returned[after[Call Return]]].
     destruct(IH target count heads tails next(add index(W 1))middle returned after Lookup Call)
      as[Returned[Restored Trace]];subst returned.
     cbn[step evalArgs evalE bind setLocs setLoc locals hd tl Nat.eqb]in Return.
     injection Return as Signal Last;subst signal last final;cbn[retVal heap]in Values|-*.
     split;[exact Values|split;[reflexivity|]].
     apply step_next;[apply Z.leb_gt;exact Done|rewrite <-Heap;exact Trace].
Qed.
End AguaLHoistBucketLoop.
Print Assumptions AguaLHoistBucketLoop.execution.
