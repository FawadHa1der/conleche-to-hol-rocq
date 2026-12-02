(** Successful original fold calls yield an ordered finite trace of the real
    declaration calls. No declaration checker result is supplied as a premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.Wf_nat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLInstallFoldNext.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLInstallFoldNext.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallFoldTrace.
Inductive Run p stepName:word->word->word->mem->word->mem->Prop:=
 |done index accumulator m:Run p stepName index index accumulator m accumulator m
 |next index limit accumulator m fuel start returned middle result final:
   index<>limit->heap start=m->
   invoke p(exec p fuel)stepName[index;accumulator]start=Ok(returned,middle)->
   Run p stepName(add index(W 1))limit(hd(W 0)returned)(heap middle)result final->
   Run p stepName index limit accumulator m result final.
Local Opaque U W add eqb.
Theorem execution p fuel goName nextName stepName index limit accumulator s values final:
 lookup p goName=Some(goFunction nextName)->lookup p nextName=Some(nextFunction goName stepName)->
 invoke p(exec p fuel)goName[index;limit;accumulator]s=Ok(values,final)->
 exists result,values=[result]/\locals final=locals s/\Run p stepName index limit accumulator(heap s)result(heap final).
Proof.
 revert index limit accumulator s values final;induction fuel using lt_wf_ind;
 intros index limit accumulator s values final Go Next Call.
 destruct fuel as[|fuel].
 - unfold invoke in Call;rewrite Go in Call;discriminate.
 - unfold invoke at 1 in Call;rewrite Go in Call.
   cbn[goFunction body exec goBody step evalC evalE evalCmp evalArgs bind heap locals localsInit nth]in Call.
   destruct(eqb index limit)eqn:Same;cbn[step evalE evalArgs bind heap locals localsInit nth]in Call.
   + apply eqb_spec in Same;subst limit;injection Call as Values Final;subst values final.
     exists accumulator;split;[reflexivity|split;[reflexivity|constructor]].
   + assert(Different:index<>limit)by(intro Equal;subst limit;rewrite eqb_refl in Same;discriminate).
     match type of Call with
     |context[invoke p ?interpreter nextName[index;limit;accumulator]?start]=>
       change interpreter with(exec p fuel)in Call;
       destruct(invoke p(exec p fuel)nextName[index;limit;accumulator]start)as[[nextValues nextFinal]|error]eqn:NextCall;
       cbn[bind]in Call;[|discriminate];
       destruct(AguaLInstallFoldNext.execution p fuel nextName goName stepName index limit accumulator start nextValues nextFinal Next NextCall)
        as(k & stepStart & stepValues & middle & goStart & returned & last & Fuel & StartHeap & Step & GoHeap & Recursive & NextValues & NextHeap & NextLocals)
     end.
     destruct(H k ltac:(lia)(add index(W 1))limit(hd(W 0)stepValues)goStart returned last Go Next Recursive)
      as[result[Returned[LastLocals Trace]]].
     rewrite Returned in NextValues;cbn[hd]in NextValues;subst nextValues.
     cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs bind retVal heap]in Call.
     injection Call as Values Final;subst values final.
     exists result;split;[reflexivity|split;[reflexivity|]].
     cbn[heap]in StartHeap;rewrite NextHeap.
     eapply next with(fuel:=k)(start:=stepStart)(returned:=stepValues)(middle:=middle).
     * exact Different.
     * exact StartHeap.
     * exact Step.
     * rewrite <-GoHeap;exact Trace.
Qed.
End AguaLInstallFoldTrace.
Print Assumptions AguaLInstallFoldTrace.execution.
