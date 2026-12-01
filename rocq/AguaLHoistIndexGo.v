(** Complete original declaration-index traversal derives its actual insertion
    calls from successful execution. The trace supplies no result oracle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistIndexGo.
Definition hoistIndexGoBody selfName namesName:=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Call[3%nat]namesName[Var 2;Binary BAdd(Const(W 1))(Binary BMul(Const(W 8))(Ld64 200(Binary BAdd(Var 0)(Var 2))))])
 (Seq(Call[4%nat]selfName[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 4]))).
Definition exactHoistIndexGo selfName namesName:=FunDecl 3 5(hoistIndexGoBody selfName namesName).
Definition selectedBase m out index:=add(W 1)(mul(W 8)(readWord m(tier0 200)(add out index))).
Inductive IndexRun p namesName out count:word->mem->mem->Prop:=
 |done:forall index m,U count<=U index->IndexRun p namesName out count index m m
 |next:forall index m fuel start returned after final,
   U index<U count->heap start=m->
   invoke p(exec p fuel)namesName[index;selectedBase m out index]start=Ok(returned,after)->
   IndexRun p namesName out count(add index(W 1))(heap after)final->
   IndexRun p namesName out count index m final.
Local Opaque U W add mul readWord.
Theorem execution p fuel selfName namesName out count index s values final:
 lookup p selfName=Some(exactHoistIndexGo selfName namesName)->
 invoke p(exec p fuel)selfName[out;count;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\IndexRun p namesName out count index(heap s)(heap final).
Proof.
 revert out count index s values final;induction fuel as[|fuel IH];intros out count index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactHoistIndexGo body exec hoistIndexGoBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add out index))as[row|error]eqn:Read;cbn[bind evalBin]in Run;[|discriminate].
     assert(Selected:selectedBase(heap s)out index=add(W 1)(mul(W 8)row)).
     { unfold selectedBase;rewrite(front_id_ld64 _ _ _ _ Read);reflexivity. }
     match type of Run with
     |context[invoke p ?interpreter namesName[index;add(W 1)(mul(W 8)row)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)namesName[index;add(W 1)(mul(W 8)row)]start)as[[inserted after]|error]eqn:Insert;cbn[bind]in Run;[|discriminate];
       pose proof(@invoke_locals p(exec p fuel)namesName[index;add(W 1)(mul(W 8)row)]start inserted after Insert)as InsertLocals
     end.
     cbn[setLocs setLoc locals hd tl evalArgs evalE evalBin bind Nat.eqb]in Run;rewrite InsertLocals in Run.
     cbn[locals localsInit nth]in Run.
     match type of Run with
     |context[invoke p ?interpreter selfName[out;count;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[out;count;add index(W 1)]start)as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH out count(add index(W 1))start returned last Lookup Call)as[Returned[Locals Trace]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     eapply next with(start:={|heap:=heap s;locals:=localsInit[out;count;index]|})(after:=after);[exact Done|reflexivity|rewrite Selected;exact Insert|exact Trace].
Qed.
End AguaLHoistIndexGo.
Print Assumptions AguaLHoistIndexGo.execution.
