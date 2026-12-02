(** The literal closure loop pops its last work-stack position and always
    processes its dependencies, even though that position is already marked. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistPairTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistPairTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistCloseGo.
Definition closeBody selfName depsName:=
 Seq(Ite(Compare Eq(Var 4)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Assign 5(Ld64 200(Binary BSub(Binary BAdd(Var 3)(Var 4))(Const(W 1)))))
 (Seq(Call[4%nat]depsName[Var 5;Var 0;Binary BAdd(Const(W 1))(Binary BMul(Const(W 8))(Ld64 200(Binary BAdd(Var 1)(Var 5))));
 Var 2;Var 3;Binary BSub(Var 4)(Const(W 1))])
 (Seq(Call[6%nat]selfName[Var 0;Var 1;Var 2;Var 3;Var 4])(Return[Var 6])))).
Definition exactCloseGo selfName depsName:=FunDecl 5 7(closeBody selfName depsName).
Definition stackKey m stack count:=readWord m(tier0 200)(sub(add stack count)(W 1)).
Definition sourceRow m order current:=add(W 1)(mul(W 8)(readWord m(tier0 200)(add order current))).
Inductive CloseRun p depsName index order target stack:word->mem->mem->Prop:=
 |done count m:count=W 0->CloseRun p depsName index order target stack count m m
 |next count m fuel start values after final:
   count<>W 0->heap start=m->
   invoke p(exec p fuel)depsName[stackKey m stack count;index;sourceRow m order(stackKey m stack count);target;stack;sub count(W 1)]start=Ok(values,after)->
   CloseRun p depsName index order target stack(walkCount values)(heap after)final->
   CloseRun p depsName index order target stack count m final.
Local Opaque U W add sub mul eqb readWord.
Theorem execution p fuel selfName depsName index order target stack count s values final:
 lookup p selfName=Some(exactCloseGo selfName depsName)->
 invoke p(exec p fuel)selfName[index;order;target;stack;count]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\CloseRun p depsName index order target stack count(heap s)(heap final).
Proof.
 revert index order target stack count s values final;induction fuel as[|fuel IH];
 intros index order target stack count s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactCloseGo body exec closeBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(eqb count(W 0))eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply X64Words.eqb_spec in Done;injection Run as Values Final;subst values final.
     split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply X64Words.eqb_false in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(sub(add stack count)(W 1)))as[key|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     assert(Key:stackKey(heap s)stack count=key)by(exact(front_id_ld64 _ _ _ _ Read)).
     cbn[setLoc heap locals Nat.eqb localsInit nth step evalE evalArgs evalBin bind]in Run.
     destruct(ld64(heap s)(tier0 200)(add order key))as[row|error]eqn:ReadRow;cbn[bind]in Run;[|discriminate].
     assert(Row:sourceRow(heap s)order key=add(W 1)(mul(W 8)row)).
     { unfold sourceRow;rewrite(front_id_ld64 _ _ _ _ ReadRow);reflexivity. }
     match type of Run with
     |context[invoke p ?interpreter depsName[key;index;add(W 1)(mul(W 8)row);target;stack;sub count(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)depsName[key;index;add(W 1)(mul(W 8)row);target;stack;sub count(W 1)]start)
       as[[depsValues after]|error]eqn:Deps;cbn[bind]in Run;[|discriminate];
       pose proof(@invoke_locals p(exec p fuel)depsName _ start depsValues after Deps)as DepsLocals
     end.
     cbn[setLocs setLoc locals hd tl evalArgs evalE evalBin bind Nat.eqb]in Run;rewrite DepsLocals in Run.
     cbn[setLoc locals heap Nat.eqb localsInit nth]in Run.
     match type of Run with
     |context[invoke p ?interpreter selfName[index;order;target;stack;?nextCount]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[index;order;target;stack;nextCount]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH index order target stack nextCount start returned last Lookup Call)as[Returned[Locals Trace]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     eapply next with(start:=setLoc(State(heap s)(localsInit[index;order;target;stack;count]))5 key)(after:=after);
     [exact Done|reflexivity|rewrite Key,Row;exact Deps|exact Trace].
Qed.
End AguaLHoistCloseGo.
Print Assumptions AguaLHoistCloseGo.execution.
