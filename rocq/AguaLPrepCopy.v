(** The complete original copy pass follows its actual selector vector and
    copies each selected record into the independent staging buffer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero AguaLPrepRecordMemory AguaLPrepCopyRecord.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero AguaLPrepRecordMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepCopy.
Definition prepCopyBody name recordName width:=
 Seq(Ite(Compare Ule(Var 1)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Call[4%nat]recordName[Var 2;Binary BAdd(Const(W 1))(Binary BMul(Const(width))(Ld64 200(Binary BAdd(Var 0)(Var 3))));Var 3;Const(W 0)])
 (Seq(Call[5%nat]name[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 5]))).
Definition exactPrepCopy name recordName width:=FunDecl 4 6(prepCopyBody name recordName width).
Definition copyRecord width m out buffer index:=recordCopyMemory(Z.to_nat(U width))m(tier0 200)(tier0 67)
 (add buffer(mul(width)index))(add(W 1)(mul(width)(readWord m(tier0 200)(add out index))))(W 0).
Fixpoint prepCopyMemory width n m out buffer index:=match n with
 |O=>m|Datatypes.S rest=>prepCopyMemory width rest(copyRecord width m out buffer index)out buffer(add index(W 1))end.
Local Opaque U W add mul set64 readWord recordCopyMemory.
Theorem execution p fuel name recordName width out count buffer index s values final:
 lookup p name=Some(exactPrepCopy name recordName width)->lookup p recordName=Some(AguaLPrepCopyRecord.exactPrepCopyRecord recordName width)->
 invoke p(exec p fuel)name[out;count;buffer;index]s=Ok(values,final)->
 values=[W 0]/\final=State(prepCopyMemory width(Z.to_nat(U count-U index))(heap s)out buffer index)(locals s).
Proof.
 revert out count buffer index s values final;induction fuel as[|fuel IH];intros out count buffer index s values final Lookup RecordLookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepCopy body exec prepCopyBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U count<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U count-U index)=0%nat)by lia;rewrite Zero;split;reflexivity.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add out index))as[chosen|error]eqn:Read;cbn[bind evalBin evalArgs evalE]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Chosen.
     match type of Run with
     |context[invoke ?program ?interpreter recordName ?args ?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)recordName args start)as[[copied afterCopy]|error]eqn:Copy;cbn[bind]in Run;[|discriminate];
       destruct(AguaLPrepCopyRecord.execution p fuel recordName width buffer(add(W 1)(mul(width)chosen))index(W 0)start copied afterCopy RecordLookup Copy)as[Copied AfterCopy];subst copied afterCopy
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs evalBin bind Nat.eqb localsInit nth]in Run.
     change(U(W 0))with 0 in Run;rewrite Z.sub_0_r in Run.
     match type of Run with
     |context[invoke ?program ?interpreter name[out;count;buffer;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)name[out;count;buffer;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH out count buffer(add index(W 1))start returned after Lookup RecordLookup Call)as[Returned After];subst returned after
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final;rewrite(hoist_zero_count count index Done);cbn[prepCopyMemory copyRecord].
     unfold copyRecord;rewrite Chosen;split;reflexivity.
Qed.
End AguaLPrepCopy.
Print Assumptions AguaLPrepCopy.execution.
