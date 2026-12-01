(** Literal preparation suffix traversal.  Its return and writes are obtained
    from the executed source recursion, including reads of the used vector. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepRest.
Definition prepRestBody name:=
 Seq(Ite(Compare Ule(Var 0)(Var 4))(Return[Var 3])Skip)
 (Seq(Ite(Compare Eq(Ld64 200(Binary BAdd(Var 2)(Var 4)))(Const(W 0)))
   (Seq(St64 200(Binary BAdd(Var 1)(Var 3))(Var 4))(Assign 3(Binary BAdd(Var 3)(Const(W 1)))))Skip)
 (Seq(Call[5%nat]name[Var 0;Var 1;Var 2;Var 3;Binary BAdd(Var 4)(Const(W 1))])(Return[Var 5]))).
Definition exactPrepRest name:=FunDecl 5 6(prepRestBody name).
Fixpoint prepRestResult n m out used next index:word*mem:=match n with
 |O=>(next,m)
 |Datatypes.S rest=>
   if U(readWord m(tier0 200)(add used index))=?0 then
     prepRestResult rest(set64 m(tier0 200)(add out next)index)out used(add next(W 1))(add index(W 1))
   else prepRestResult rest m out used next(add index(W 1))
 end.
Local Opaque U W add set64 readWord.
Theorem prep_rest_execution p fuel name count out used next index s values final:
 lookup p name=Some(exactPrepRest name)->
 invoke p(exec p fuel)name[count;out;used;next;index]s=Ok(values,final)->
 let result:=prepRestResult(Z.to_nat(U count-U index))(heap s)out used next index in
 values=[fst result]/\final=State(snd result)(locals s).
Proof.
 revert count out used next index s values final;induction fuel as[|fuel IH];intros count out used next index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepRest body exec prepRestBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;reflexivity.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add used index))as[mark|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Mark.
     cbn[evalCmp]in Run;unfold X64Words.eqb in Run;change(U(W 0))with 0 in Run.
     destruct(U mark=?0)eqn:Keep;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     * destruct(bound(add out next)(words(heap s)(tier0 200)))eqn:Room;cbn[bind]in Run;[|discriminate].
       cbn[step evalE evalArgs evalBin bind heap setHeap setLoc locals localsInit nth Nat.eqb]in Run.
       match type of Run with
       |context[invoke ?program ?interpreter name [count;out;used;add next(W 1);add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[count;out;used;add next(W 1);add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(IH count out used(add next(W 1))(add index(W 1))start returned after Lookup Call)as[Returned After];rewrite Returned,After in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepRestResult].
       rewrite Mark,Keep;split;reflexivity.
     * match type of Run with
       |context[invoke ?program ?interpreter name [count;out;used;next;add index(W 1)]?start]=>
         change interpreter with(exec p fuel)in Run;
         destruct(invoke p(exec p fuel)name[count;out;used;next;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
         destruct(IH count out used next(add index(W 1))start returned after Lookup Call)as[Returned After];rewrite Returned,After in Run
       end.
       cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
       injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepRestResult].
       rewrite Mark,Keep;split;reflexivity.
Qed.
End AguaLPrepRest.
Print Assumptions AguaLPrepRest.prep_rest_execution.
