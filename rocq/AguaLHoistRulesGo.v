(** The original recursive rule traversal reads each concrete RHS at
    offset eight of its eleven-word permanent record, in stored order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistPairTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet AguaLHoistPairTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRulesGo.
Definition rulesBody selfName walkName:=
 Seq(Ite(Compare Ule(Var 6)(Var 7))(Return[Var 4])Skip)
 (Seq(Call[4%nat]walkName[Ld64 68(Binary BAdd(Binary BAdd(Var 5)(Binary BMul(Const(W 11))(Var 7)))(Const(W 8)));
 Var 1;Var 0;Var 2;Var 3;Var 4;Const(W 4000000000)])
 (Seq(Call[8%nat]selfName[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Binary BAdd(Var 7)(Const(W 1))])(Return[Var 8]))).
Definition exactRulesGo selfName walkName:=FunDecl 8 9(rulesBody selfName walkName).
Definition ruleKey m base cursor:=readWord m(tier0 68)(add(add base(mul(W 11)cursor))(W 8)).
Inductive RulesRun p walkName current index target stack base bound:word->word->mem->word->mem->Prop:=
 |done cursor count m:U bound<=U cursor->RulesRun p walkName current index target stack base bound cursor count m count m
 |next cursor count m fuel start values after finalCount final:
   U cursor<U bound->heap start=m->
   invoke p(exec p fuel)walkName[ruleKey m base cursor;index;current;target;stack;count;W 4000000000]start=Ok(values,after)->
   RulesRun p walkName current index target stack base bound(add cursor(W 1))(walkCount values)(heap after)finalCount final->
   RulesRun p walkName current index target stack base bound cursor count m finalCount final.
Local Opaque U W add mul readWord.
Theorem execution p fuel selfName walkName current index target stack count base bound cursor s values final:
 lookup p selfName=Some(exactRulesGo selfName walkName)->
 invoke p(exec p fuel)selfName[current;index;target;stack;count;base;bound;cursor]s=Ok(values,final)->
 exists finalCount,values=[finalCount]/\locals final=locals s/\
 RulesRun p walkName current index target stack base bound cursor count(heap s)finalCount(heap final).
Proof.
 revert current index target stack count base bound cursor s values final;induction fuel as[|fuel IH];
 intros current index target stack count base bound cursor s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactRulesGo body exec rulesBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U bound<=?U cursor)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     exists count;split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 68)(add(add base(mul(W 11)cursor))(W 8)))as[key|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     assert(Key:ruleKey(heap s)base cursor=key)by(exact(front_id_ld64 _ _ _ _ Read)).
     match type of Run with
     |context[invoke p ?interpreter walkName[key;index;current;target;stack;count;W 4000000000]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)walkName[key;index;current;target;stack;count;W 4000000000]start)
       as[[walkValues after]|error]eqn:Walk;cbn[bind]in Run;[|discriminate];
       pose proof(@invoke_locals p(exec p fuel)walkName _ start walkValues after Walk)as WalkLocals
     end.
     cbn[setLocs setLoc locals hd tl evalArgs evalE evalBin bind Nat.eqb]in Run;rewrite WalkLocals in Run.
     cbn[locals localsInit nth]in Run.
     match type of Run with
     |context[invoke p ?interpreter selfName[current;index;target;stack;?nextCount;base;bound;add cursor(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[current;index;target;stack;nextCount;base;bound;add cursor(W 1)]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH current index target stack nextCount base bound(add cursor(W 1))start returned last Lookup Call)
       as[finalCount[Returned[Locals Trace]]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;exists finalCount;split;[reflexivity|split;[reflexivity|]].
     eapply next with(start:=State(heap s)(localsInit[current;index;target;stack;count;base;bound;cursor]))(after:=after);
     [exact Done|reflexivity|rewrite Key;exact Walk|exact Trace].
Qed.
End AguaLHoistRulesGo.
Print Assumptions AguaLHoistRulesGo.execution.
