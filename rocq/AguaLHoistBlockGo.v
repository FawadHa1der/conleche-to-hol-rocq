(** Successful original block traversal yields a finite trace of actual
    type walks and conditional rule calls, with their physical heap order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistBlockCode AguaLHoistBlockRules.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet
 AguaLHoistPairTrace AguaLHoistBlockCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBlockGo.
Local Opaque U W add readWord blockRules.
Theorem execution p fuel selfName walkName rulesName current index target stack count base bound cursor s values final:
 lookup p selfName=Some(exactBlockGo selfName walkName rulesName)->
 invoke p(exec p fuel)selfName[current;index;target;stack;count;base;bound;cursor]s=Ok(values,final)->
 exists finalCount,values=[finalCount]/\locals final=locals s/\
 BlockRun p walkName rulesName current index target stack base bound cursor count(heap s)finalCount(heap final).
Proof.
 revert current index target stack count base bound cursor s values final;induction fuel as[|fuel IH];
 intros current index target stack count base bound cursor s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactBlockGo body exec blockBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U bound<=?U cursor)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     exists count;split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 68)(add base cursor))as[pointer|error]eqn:Pointer;cbn[bind]in Run;[|discriminate].
     cbn[step evalE evalArgs evalBin bind setLoc locals heap Nat.eqb]in Run.
     destruct(ld64(heap s)(tier0 68)(add pointer(W 4)))as[key|error]eqn:TypeRead;cbn[bind]in Run;[|discriminate].
     assert(PointerKey:blockPointer(heap s)base cursor=pointer)by(exact(front_id_ld64 _ _ _ _ Pointer)).
     assert(TypeKey:memberType(heap s)pointer=key)by(exact(front_id_ld64 _ _ _ _ TypeRead)).
     cbn[localsInit nth]in Run.
     match type of Run with
     |context[invoke p ?interpreter walkName[key;index;current;target;stack;count;W 4000000000]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)walkName[key;index;current;target;stack;count;W 4000000000]start)
       as[[walkValues afterType]|error]eqn:Walk;cbn[bind]in Run;[|discriminate];
       pose proof(@invoke_locals p(exec p fuel)walkName _ start walkValues afterType Walk)as WalkLocals
     end.
     cbn[setLocs hd tl]in Run.
     match type of Run with
     |context[step p ?interpreter(blockRules rulesName)?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(step p(exec p fuel)(blockRules rulesName)start)as[[signal afterRules]|error]eqn:Rules;cbn[bind]in Run;[|discriminate];
       destruct(AguaLHoistBlockRules.execution p fuel rulesName start signal afterRules Rules)as[Signal[Part Other]];subst signal
     end.
     assert(Arguments:forall i,(i<8)%nat->i<>4%nat->locals afterRules i=localsInit[current;index;target;stack;count;base;bound;cursor]i).
     { intros i Small Different;rewrite(Other i Different);cbn[setLoc locals].
       assert(Four:(i=?4)%nat=false)by(apply Nat.eqb_neq;exact Different);rewrite Four,WalkLocals;cbn[setLoc locals].
       assert(Eight:(i=?8)%nat=false)by(apply Nat.eqb_neq;lia);rewrite Eight;reflexivity. }
     cbn[setLoc locals heap Nat.eqb]in Part;rewrite WalkLocals in Part;cbn[setLoc locals Nat.eqb localsInit nth]in Part.
     cbn[step evalArgs evalE evalBin bind]in Run.
     rewrite(Arguments 0%nat ltac:(lia)ltac:(lia)),(Arguments 1%nat ltac:(lia)ltac:(lia)),
       (Arguments 2%nat ltac:(lia)ltac:(lia)),(Arguments 3%nat ltac:(lia)ltac:(lia)),
       (Arguments 5%nat ltac:(lia)ltac:(lia)),(Arguments 6%nat ltac:(lia)ltac:(lia)),(Arguments 7%nat ltac:(lia)ltac:(lia))in Run.
     cbn[localsInit nth]in Run.
     match type of Run with
     |context[invoke p ?interpreter selfName[current;index;target;stack;locals afterRules 4;base;bound;add cursor(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)selfName[current;index;target;stack;locals afterRules 4;base;bound;add cursor(W 1)]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH current index target stack(locals afterRules 4)base bound(add cursor(W 1))start returned last Lookup Call)
       as[finalCount[Returned[Locals Trace]]];subst returned
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;exists finalCount;split;[reflexivity|split;[reflexivity|]].
     eapply next with(start:=setLoc(State(heap s)(localsInit[current;index;target;stack;count;base;bound;cursor]))8 pointer)
       (afterType:=afterType)(afterCount:=locals afterRules 4)(afterRules:=heap afterRules).
     * exact Done.
     * reflexivity.
     * rewrite PointerKey,TypeKey;exact Walk.
     * rewrite PointerKey;exact Part.
     * exact Trace.
Qed.
End AguaLHoistBlockGo.
Print Assumptions AguaLHoistBlockGo.execution.
