(** The literal outer hoist_targets_go recursion reads the original order
    vector and performs one physical operation arm at each remaining row. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistCloseGo AguaLHoistOperationArm.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistCloseGo AguaLHoistOperationArm.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOperationLoop.
Definition loopBody selfName recordName depsName walkName:=
 Seq(Ite(Compare Ule(Var 1)(Var 4))(Return[Const(W 0)])Skip)
 (Seq(Assign 5(Binary BAdd(Const(W 1))(Binary BMul(Const(W 8))(Ld64 200(Binary BAdd(Var 0)(Var 4))))))
 (Seq(AguaLHoistOperationArm.body recordName depsName walkName)
 (Seq(Call[11%nat]selfName[Var 0;Var 1;Var 2;Var 3;Binary BAdd(Var 4)(Const(W 1))])(Return[Var 11])))).
Definition exactLoop selfName recordName depsName walkName:=FunDecl 5 12(loopBody selfName recordName depsName walkName).
Inductive OperationRun p recordName depsName walkName order count target stack:word->mem->mem->Prop:=
 |done index m:U count<=U index->OperationRun p recordName depsName walkName order count target stack index m m
 |next index before middle after:
  U index<U count->
  Action p recordName depsName walkName index order target stack(sourceRow before order index)before middle->
  OperationRun p recordName depsName walkName order count target stack(add index(W 1))middle after->
  OperationRun p recordName depsName walkName order count target stack index before after.
Local Opaque U W add mul eqb readWord AguaLHoistOperationArm.body.
Theorem execution p fuel selfName recordName depsName walkName order count target stack index s values final:
 lookup p selfName=Some(exactLoop selfName recordName depsName walkName)->
 invoke p(exec p fuel)selfName[order;count;target;stack;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 OperationRun p recordName depsName walkName order count target stack index(heap s)(heap final).
Proof.
 revert order count target stack index s values final;induction fuel as[|fuel IH];
 intros order count target stack index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactLoop AguaL.body exec loopBody step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done.
     destruct(ld64(heap s)(tier0 200)(add order index))as[row|error]eqn:Read;cbn[bind evalBin]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Row.
     match type of Run with
     |context[step p ?interpreter(AguaLHoistOperationArm.body recordName depsName walkName)?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(step p(exec p fuel)(AguaLHoistOperationArm.body recordName depsName walkName)start)
       as[[signal middle]|error]eqn:Arm;cbn[bind]in Run;[|discriminate];
       destruct(AguaLHoistOperationArm.execution p fuel recordName depsName walkName start signal middle Arm)
        as[Signal[Action Locals]];subst signal
     end.
     cbn[bind step evalE evalArgs evalBin]in Run.
     rewrite(Locals 0%nat ltac:(lia)),(Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),
      (Locals 3%nat ltac:(lia)),(Locals 4%nat ltac:(lia))in Run.
     cbn[setLoc heap locals localsInit nth Nat.eqb]in Run,Action.
     match type of Run with
     |context[invoke p ?interpreter selfName[order;count;target;stack;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[order;count;target;stack;add index(W 1)]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH order count target stack(add index(W 1))start returned last Lookup Call)
        as[Returned[LastLocals Trace]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     eapply next;[exact Done| |exact Trace].
     unfold sourceRow;rewrite Row;exact Action.
Qed.
End AguaLHoistOperationLoop.
Print Assumptions AguaLHoistOperationLoop.execution.
