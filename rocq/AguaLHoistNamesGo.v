(** Complete original block-name traversal derives its actual insertion
    calls from successful execution. The trace supplies no result oracle. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNamesGo.
Definition hoistNamesGoBody selfName insertName:=
 Seq(Ite(Compare Ule(Var 2)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Call[4%nat]insertName[Ld64 68(Binary BAdd(Ld64 68(Binary BAdd(Var 1)(Var 3)))(Const(W 1)));Var 0])
 (Seq(Call[5%nat]selfName[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 5]))).
Definition exactHoistNamesGo selfName insertName:=FunDecl 4 6(hoistNamesGoBody selfName insertName).
Definition blockName m base index:=readWord m(tier0 68)(add(readWord m(tier0 68)(add base index))(W 1)).
Inductive NamesRun p insertName position base count:word->mem->mem->Prop:=
 |done:forall index m,U count<=U index->NamesRun p insertName position base count index m m
 |next:forall index m fuel start returned after final,
   U index<U count->heap start=m->
   invoke p(exec p fuel)insertName[blockName m base index;position]start=Ok(returned,after)->
   NamesRun p insertName position base count(add index(W 1))(heap after)final->
   NamesRun p insertName position base count index m final.
Local Opaque U W add readWord.
Theorem execution p fuel selfName insertName position base count index s values final:
 lookup p selfName=Some(exactHoistNamesGo selfName insertName)->
 invoke p(exec p fuel)selfName[position;base;count;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\NamesRun p insertName position base count index(heap s)(heap final).
Proof.
 revert position base count index s values final;induction fuel as[|fuel IH];intros position base count index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactHoistNamesGo body exec hoistNamesGoBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 68)(add base index))as[pointer|error]eqn:Pointer;cbn[bind evalBin]in Run;[|discriminate].
     destruct(ld64(heap s)(tier0 68)(add pointer(W 1)))as[name|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     assert(Name:blockName(heap s)base index=name).
     { unfold blockName;rewrite(front_id_ld64 _ _ _ _ Pointer);exact(front_id_ld64 _ _ _ _ Read). }
     match type of Run with
     |context[invoke p ?interpreter insertName[name;position]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)insertName[name;position]start)as[[inserted after]|error]eqn:Insert;cbn[bind]in Run;[|discriminate];
       pose proof(@invoke_locals p(exec p fuel)insertName[name;position]start inserted after Insert)as InsertLocals
     end.
     cbn[setLocs setLoc locals hd tl evalArgs evalE evalBin bind Nat.eqb]in Run;rewrite InsertLocals in Run.
     cbn[locals localsInit nth]in Run.
     match type of Run with
     |context[invoke p ?interpreter selfName[position;base;count;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[position;base;count;add index(W 1)]start)as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH position base count(add index(W 1))start returned last Lookup Call)as[Returned[Locals Trace]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
     eapply next with(start:={|heap:=heap s;locals:=localsInit[position;base;count;index]|})(after:=after);[exact Done|reflexivity|rewrite Name;exact Insert|exact Trace].
Qed.
End AguaLHoistNamesGo.
Print Assumptions AguaLHoistNamesGo.execution.
