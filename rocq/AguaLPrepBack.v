(** Complete original copy-back recursion, deriving the final declaration
    memory from each executed eight-cell record copy. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLHoistZero AguaLPrepRecordMemory AguaLPrepBackRecord.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLHoistZero AguaLPrepRecordMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepBack.
Definition prepBackBody name recordName(width:word):=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Call[3%nat]recordName[Var 0;Var 2;Const(W 0)])
 (Seq(Call[4%nat]name[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 4]))).
Definition exactPrepBack name recordName width:=FunDecl 3 5(prepBackBody name recordName width).
Definition backRecord width m buffer index:=recordCopyMemory(Z.to_nat(U width))m(tier0 67)(tier0 200)
 (add(W 1)(mul(width)index))(add buffer(mul(width)index))(W 0).
Fixpoint prepBackMemory width n m buffer index:=match n with
 |O=>m|Datatypes.S rest=>prepBackMemory width rest(backRecord width m buffer index)buffer(add index(W 1))end.
Local Opaque U W add mul set64 readWord recordCopyMemory.
Theorem execution p fuel name recordName width buffer count index s values final:
 lookup p name=Some(exactPrepBack name recordName width)->lookup p recordName=Some(AguaLPrepBackRecord.exactPrepBackRecord recordName width)->
 invoke p(exec p fuel)name[buffer;count;index]s=Ok(values,final)->
 values=[W 0]/\final=State(prepBackMemory width(Z.to_nat(U count-U index))(heap s)buffer index)(locals s).
Proof.
 revert buffer count index s values final;induction fuel as[|fuel IH];intros buffer count index s values final Lookup RecordLookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepBack body exec prepBackBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;reflexivity.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     match type of Run with
     |context[invoke ?program ?interpreter recordName ?args ?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)recordName args start)as[[copied afterCopy]|error]eqn:Copy;cbn[bind]in Run;[|discriminate];
       destruct(AguaLPrepBackRecord.execution p fuel recordName width buffer index(W 0)start copied afterCopy RecordLookup Copy)as[Copied AfterCopy];subst copied afterCopy
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs evalBin bind Nat.eqb localsInit nth]in Run.
     change(U(W 0))with 0 in Run;rewrite Z.sub_0_r in Run.
     match type of Run with
     |context[invoke ?program ?interpreter name[buffer;count;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)name[buffer;count;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH buffer count(add index(W 1))start returned after Lookup RecordLookup Call)as[Returned After];subst returned after
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepBackMemory backRecord];split;reflexivity.
Qed.
End AguaLPrepBack.
Print Assumptions AguaLPrepBack.execution.
