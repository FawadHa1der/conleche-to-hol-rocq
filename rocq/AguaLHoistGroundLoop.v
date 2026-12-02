(** The original hoist_deps recursion reads dependency names in vector
    order, performs the exact conditional closure action, and advances. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistGroundAction AguaLHoistGroundBranch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistGroundAction AguaLHoistGroundBranch.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistGroundLoop.
Definition depsBody selfName indexName closureName:=
 Seq(Ite(Compare Ule(Var 2)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Call[7%nat]indexName[Ld64 200(Binary BAdd(Var 1)(Var 3))])
 (Seq(branch closureName)
 (Seq(Call[9%nat]selfName[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1));Var 4;Var 5;Var 6])(Return[Var 9])))).
Definition exactDeps selfName indexName closureName:=FunDecl 7 10(depsBody selfName indexName closureName).
Inductive GroundRun p indexName closureName index base count order target stack:word->mem->mem->Prop:=
 |done position m:U count<=U position->GroundRun p indexName closureName index base count order target stack position m m
 |next position m fuel start found afterIndex middle final:
  U position<U count->heap start=m->
  invoke p(exec p fuel)indexName[readWord m(tier0 200)(add base position)]start=Ok(found,afterIndex)->
  Action p closureName index order target stack(hd(W 0)found)(heap afterIndex)middle->
  GroundRun p indexName closureName index base count order target stack(add position(W 1))middle final->
  GroundRun p indexName closureName index base count order target stack position m final.
Local Opaque U W add eqb readWord branch.
Theorem execution p fuel selfName indexName closureName index base count position order target stack s values final:
 lookup p selfName=Some(exactDeps selfName indexName closureName)->
 invoke p(exec p fuel)selfName[index;base;count;position;order;target;stack]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\
 GroundRun p indexName closureName index base count order target stack position(heap s)(heap final).
Proof.
 revert index base count position order target stack s values final;induction fuel as[|fuel IH];
 intros index base count position order target stack s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactDeps body exec depsBody step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
   destruct(U count<=?U position)eqn:Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done.
     destruct(ld64(heap s)(tier0 200)(add base position))as[key|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Key.
     match type of Run with
     |context[invoke p ?interpreter indexName[key]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)indexName[key]start)as[[found afterIndex]|error]eqn:Index;cbn[bind]in Run;[|discriminate];
       pose proof(@invoke_locals p(exec p fuel)indexName _ start found afterIndex Index)as IndexLocals
     end.
     cbn[setLocs setLoc locals hd tl Nat.eqb]in Run.
     match type of Run with
     |context[step p(exec p fuel)(branch closureName)?start]=>
       destruct(step p(exec p fuel)(branch closureName)start)as[[signal afterBranch]|error]eqn:Branch;cbn[bind]in Run;[|discriminate];
       destruct(AguaLHoistGroundBranch.execution p fuel closureName start signal afterBranch Branch)as[Signal[Action Locals]];subst signal
     end.
     cbn[bind step evalE evalArgs evalBin]in Run.
     rewrite(Locals 0%nat ltac:(discriminate)),(Locals 1%nat ltac:(discriminate)),(Locals 2%nat ltac:(discriminate)),
      (Locals 3%nat ltac:(discriminate)),(Locals 4%nat ltac:(discriminate)),(Locals 5%nat ltac:(discriminate)),(Locals 6%nat ltac:(discriminate))in Run.
     cbn[setLoc locals Nat.eqb]in Run;rewrite IndexLocals in Run;cbn[heap locals localsInit nth]in Run.
     cbn[setLoc heap locals Nat.eqb]in Action;rewrite IndexLocals in Action;cbn[heap locals localsInit nth]in Action.
     match type of Run with
     |context[invoke p ?interpreter selfName[index;base;count;add position(W 1);order;target;stack]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[index;base;count;add position(W 1);order;target;stack]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH index base count(add position(W 1))order target stack start returned last Lookup Call)as[Returned[LastLocals Trace]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     eapply next with(start:=State(heap s)(localsInit[index;base;count;position;order;target;stack]))(found:=found)(afterIndex:=afterIndex)(middle:=heap afterBranch).
     * exact Done.
     * reflexivity.
     * rewrite Key;exact Index.
     * exact Action.
     * exact Trace.
Qed.
End AguaLHoistGroundLoop.
Print Assumptions AguaLHoistGroundLoop.execution.
