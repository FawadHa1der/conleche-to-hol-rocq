(** Successful original slice_has recursion, including the exact stopping
    comparison, actual loaded word, and increasing source cursor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLFrontIdGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLSliceHasTrace.
Definition sliceBody selfName:=
 Seq(Ite(Compare Ule(Var 1)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Ld64 200(Binary BAdd(Var 0)(Var 3)))(Var 2))(Return[Const(W 1)])Skip)
 (Seq(Call[4%nat]selfName[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 4]))).
Definition exactSlice selfName:=FunDecl 4 5(sliceBody selfName).
Inductive HasRun base count query:word->mem->word->Prop:=
 |done position m:U count<=U position->HasRun base count query position m(W 0)
 |found position m:U position<U count->eqb(readWord m(tier0 200)(add base position))query=true->
   HasRun base count query position m(W 1)
 |next position m answer:U position<U count->eqb(readWord m(tier0 200)(add base position))query=false->
   HasRun base count query(add position(W 1))m answer->HasRun base count query position m answer.
Local Opaque U W add eqb readWord.
Theorem execution p fuel selfName base count query position s values final:
 lookup p selfName=Some(exactSlice selfName)->
 invoke p(exec p fuel)selfName[base;count;query;position]s=Ok(values,final)->
 final=s/\exists answer,values=[answer]/\HasRun base count query position(heap s)answer.
Proof.
 revert base count query position s values final;induction fuel as[|fuel IH];
 intros base count query position s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactSlice body exec sliceBody step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
   destruct(U count<=?U position)eqn:Done;cbn[step evalC evalE evalCmp evalArgs evalBin bind heap locals localsInit nth]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     split;[destruct s;reflexivity|exists(W 0);split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done.
     destruct(ld64(heap s)(tier0 200)(add base position))as[key|error]eqn:Read;cbn[bind evalCmp]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Key.
     destruct(eqb key query)eqn:Found;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     * injection Run as Values Final;subst values final.
       split;[destruct s;reflexivity|exists(W 1);split;[reflexivity|apply found;[exact Done|]]].
       rewrite Key;exact Found.
     * match type of Run with
       |context[invoke p ?interpreter selfName[base;count;query;add position(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)selfName[base;count;query;add position(W 1)]start)
          as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(IH base count query(add position(W 1))start returned last Lookup Call)
          as[Last[answer[Returned Trace]]];subst last returned
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final.
       split;[destruct s;reflexivity|exists answer;split;[reflexivity|]].
       apply next;[exact Done|rewrite Key;exact Found|exact Trace].
Qed.
End AguaLSliceHasTrace.
Print Assumptions AguaLSliceHasTrace.execution.
