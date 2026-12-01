(** The original hoist_zero call performs exactly the checked number of
    consecutive workspace writes; its own recursion supplies the result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistZero.
Definition hoistZeroBody name:=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(St64 200(Binary BAdd(Var 0)(Var 2))(Const(W 0)))
 (Seq(Call[3%nat]name[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 3]))).
Definition exactHoistZero name:=FunDecl 3 4(hoistZeroBody name).
Fixpoint hoistZeroMemory m base index n:=match n with
 |O=>m
 |Datatypes.S rest=>hoistZeroMemory(set64 m(tier0 200)(add base index)(W 0))base(add index(W 1))rest
 end.
Local Opaque U W add set64.
Lemma hoist_zero_count count index:U index<U count->
 Z.to_nat(U count-U index)=Datatypes.S(Z.to_nat(U count-U(add index(W 1)))).
Proof.
 intro Before;assert(Next:U(add index(W 1))=U index+1).
 { rewrite add_unsigned;change((U index+1)mod wordModulus=U index+1);apply Z.mod_small;pose proof(U_range index);pose proof(U_range count);lia. }
 rewrite Next;rewrite <-Z2Nat.inj_succ by lia;f_equal;lia.
Qed.
Theorem hoist_zero_execution p fuel name base count index s values final:
 lookup p name=Some(exactHoistZero name)->
 invoke p(exec p fuel)name[base;count;index]s=Ok(values,final)->
 values=[W 0]/\final=State(hoistZeroMemory(heap s)base index(Z.to_nat(U count-U index)))(locals s).
Proof.
 revert base count index s values final;induction fuel as[|fuel IH];intros base count index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactHoistZero body exec hoistZeroBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;reflexivity.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(bound(add base index)(words(heap s)(tier0 200)))eqn:Room;cbn[bind]in Run;[|discriminate].
     cbn[step evalE evalArgs evalBin bind heap setHeap locals localsInit nth]in Run.
     match type of Run with
     |context[invoke ?program ?interpreter name [base;count;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)name[base;count;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH base count(add index(W 1))start returned after Lookup Call)as[Returned After];subst returned after
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);split;reflexivity.
Qed.
End AguaLHoistZero.
Print Assumptions AguaLHoistZero.hoist_zero_execution.
