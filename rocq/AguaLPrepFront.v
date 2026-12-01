(** The literal front-prelude traversal.  Every iteration retains its actual
    declaration-key call, exact read-only first search and concrete two-array
    writes; the trace is derived from successful execution, never supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLPrepFind AguaLDeclDeclares AguaLDeclDeclaresRows.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory AguaLPrepFind AguaLDeclDeclares AguaLDeclDeclaresRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepFront.
Definition prepFrontBody name key search:=
 Seq(Ite(Compare Ule(Var 0)(Var 4))(Return[Const(W 0)])Skip)
 (Seq(Call[5%nat]key[Var 4])
 (Seq(Call[6%nat]search[Var 3;Var 1;Var 5;Var 0])
 (Seq(Ite(Compare Ne(Var 6)(Const(W 0)))
   (Seq(St64 200(Binary BSub(Binary BAdd(Var 3)(Var 6))(Const(W 1)))(Const(W 1)))
       (St64 200(Binary BAdd(Var 2)(Var 4))(Binary BSub(Var 6)(Const(W 1)))))
   (St64 200(Binary BAdd(Var 2)(Var 4))(Var 4)))
 (Seq(Call[7%nat]name[Var 0;Var 1;Var 2;Var 3;Binary BAdd(Var 4)(Const(W 1))])(Return[Var 7]))))).
Definition exactPrepFront name key search:=FunDecl 5 8(prepFrontBody name key search).
Definition prepFrontWrite m out used index found:=
 if X64Words.eqb found(W 0)then set64 m(tier0 200)(add out index)index
 else set64(set64 m(tier0 200)(sub(add used found)(W 1))(W 1))(tier0 200)(add out index)(sub found(W 1)).
Inductive PrepFrontRun p key pre total out used:word->mem->mem->Prop:=
|prep_front_done index m:U pre<=U index->PrepFrontRun p key pre total out used index m m
|prep_front_step index m fuel start returned after final:
 U index<U pre->heap start=m->
 invoke p(exec p fuel)key[index]start=Ok(returned,after)->
 PrepFrontRun p key pre total out used(add index(W 1))
   (prepFrontWrite(heap after)out used index
      (prepFindResult(Z.to_nat(U total-U pre))(heap after)used(hd(W 0)returned)pre))final->
 PrepFrontRun p key pre total out used index m final.
Local Opaque U W add sub set64 prepFindResult.
Theorem prep_front_execution p fuel name key search declares rows pre total out used index s values final:
 lookup p name=Some(exactPrepFront name key search)->
 lookup p search=Some(exactPrepFind search declares)->
 lookup p declares=Some(exactDeclDeclares rows)->lookup p rows=Some(exactDeclDeclaresRows rows)->
 invoke p(exec p fuel)name[pre;total;out;used;index]s=Ok(values,final)->
 values=[W 0]/\locals final=locals s/\PrepFrontRun p key pre total out used index(heap s)(heap final).
Proof.
 revert pre total out used index s values final;induction fuel as[|fuel IH];intros pre total out used index s values final Lookup Search Declares Rows Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepFront body exec prepFrontBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U pre<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     split;[reflexivity|split;[reflexivity|constructor;exact Done]].
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     match type of Run with
     |context[invoke ?program ?interpreter key [index]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)key[index]start)as[[returned after]|error]eqn:KeyCall;cbn[bind]in Run;[|discriminate]
     end.
     pose proof(@invoke_locals _ _ _ _ _ _ _ KeyCall)as KeyLocals.
     cbn[locals]in KeyLocals.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs evalBin bind Nat.eqb]in Run.
     rewrite KeyLocals in Run;cbn[localsInit nth]in Run.
     match type of Run with
     |context[invoke ?program ?interpreter search [used;total;?k;pre]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)search[used;total;k;pre]start)as[[foundValues foundAfter]|error]eqn:SearchCall;cbn[bind]in Run;[|discriminate];
       destruct(prep_find_execution p fuel search declares rows used total k pre start foundValues foundAfter Search Declares Rows SearchCall)as[FoundValues FoundAfter];subst foundAfter;rewrite FoundValues in Run
     end.
     cbn[setLocs setLoc locals heap hd tl step evalC evalE evalArgs evalBin evalCmp bind Nat.eqb]in Run.
     rewrite KeyLocals in Run;cbn[localsInit nth]in Run.
     destruct(X64Words.eqb(prepFindResult(Z.to_nat(U total-U pre))(heap after)used(hd(W 0)returned)pre)(W 0))eqn:Found;
       cbn[negb step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     * destruct(bound(add out index)(words(heap after)(tier0 200)))eqn:OutRoom;cbn[bind]in Run;[|discriminate].
       cbn[setHeap setLocs setLoc heap locals step evalE evalArgs evalBin bind Nat.eqb]in Run;try rewrite KeyLocals in Run;cbn[localsInit nth]in Run.
       match type of Run with
       |context[invoke ?program ?interpreter name [pre;total;out;used;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[pre;total;out;used;add index(W 1)]start)as[[tailValues tailAfter]|error]eqn:TailCall;cbn[bind]in Run;[|discriminate];
         destruct(IH pre total out used(add index(W 1))start tailValues tailAfter Lookup Search Declares Rows TailCall)as[TailValues[Locals Trace]];rewrite TailValues in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
       eapply prep_front_step with (fuel:=fuel)(start:=State(heap s)(localsInit[pre;total;out;used;index]))(returned:=returned)(after:=after);[exact Done|reflexivity|exact KeyCall|].
       unfold prepFrontWrite;rewrite Found;exact Trace.
     * destruct(bound(sub(add used(prepFindResult(Z.to_nat(U total-U pre))(heap after)used(hd(W 0)returned)pre))(W 1))(words(heap after)(tier0 200)))eqn:MarkRoom;cbn[bind]in Run;[|discriminate].
       cbn[setHeap setLocs setLoc heap locals step evalE evalArgs evalBin bind Nat.eqb]in Run;try rewrite KeyLocals in Run;cbn[localsInit nth]in Run.
       match type of Run with
       |context[bound(add out index)?array]=>destruct(bound(add out index)array)eqn:OutRoom;cbn[bind]in Run;[|discriminate]
       end.
       cbn[setHeap setLocs setLoc heap locals step evalE evalArgs evalBin bind Nat.eqb]in Run;try rewrite KeyLocals in Run;cbn[localsInit nth]in Run.
       match type of Run with
       |context[invoke ?program ?interpreter name [pre;total;out;used;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[pre;total;out;used;add index(W 1)]start)as[[tailValues tailAfter]|error]eqn:TailCall;cbn[bind]in Run;[|discriminate];
         destruct(IH pre total out used(add index(W 1))start tailValues tailAfter Lookup Search Declares Rows TailCall)as[TailValues[Locals Trace]];rewrite TailValues in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;split;[reflexivity|split;[reflexivity|]].
       eapply prep_front_step with (fuel:=fuel)(start:=State(heap s)(localsInit[pre;total;out;used;index]))(returned:=returned)(after:=after);[exact Done|reflexivity|exact KeyCall|].
       unfold prepFrontWrite;rewrite Found;exact Trace.
Qed.
End AguaLPrepFront.
Print Assumptions AguaLPrepFront.prep_front_execution.
