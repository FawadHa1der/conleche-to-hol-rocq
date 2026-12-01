(** Original prep_back_rec: writes all eight copied cells back to the
    selected declaration-table position, with its result derived by execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero AguaLPrepRecordMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet AguaLHoistZero AguaLPrepRecordMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepBackRecord.
Definition prepBackRecordBody name width:=
 Seq(Ite(Compare Ule(Const(width))(Var 2))(Return[Const(W 0)])Skip)
 (Seq(St64 67(Binary BAdd(Binary BAdd(Const(W 1))(Binary BMul(Const(width))(Var 1)))(Var 2))
   (Ld64 200(Binary BAdd(Binary BAdd(Var 0)(Binary BMul(Const(width))(Var 1)))(Var 2))))
 (Seq(Call[3%nat]name[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 3]))).
Definition exactPrepBackRecord name width:=FunDecl 3 4(prepBackRecordBody name width).
Local Opaque U W add mul set64 readWord recordCopyMemory.
Theorem execution p fuel name width base record index s values final:
 lookup p name=Some(exactPrepBackRecord name width)->
 invoke p(exec p fuel)name[base;record;index]s=Ok(values,final)->
 values=[W 0]/\final=State(recordCopyMemory(Z.to_nat(U(width)-U index))(heap s)(tier0 67)(tier0 200)(add(W 1)(mul(width)record))(add base(mul(width)record))index)(locals s).
Proof.
 revert base record index s values final;induction fuel as[|fuel IH];intros base record index s values final Lookup Run.
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[exactPrepBackRecord body exec prepBackRecordBody step evalC evalE evalCmp evalArgs evalBin bind locals localsInit nth]in Run.
   destruct(U(width)<=?U index)eqn:Done;cbn[step evalE evalArgs bind retVal heap locals]in Run.
   + apply Z.leb_le in Done;injection Run as Values Final;subst values final.
     assert(Zero:Z.to_nat(U(width)-U index)=0%nat)by lia;rewrite Zero;split;reflexivity.
   + apply Z.leb_gt in Done;cbn[step evalE evalArgs evalBin bind heap locals localsInit nth]in Run.
     destruct(ld64(heap s)(tier0 200)(add(add base(mul(width)record))index))as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     pose proof(front_id_ld64 _ _ _ _ Read)as Value.
     destruct(bound(add(add(W 1)(mul(width)record))index)(words(heap s)(tier0 67)))eqn:Room;cbn[bind]in Run;[|discriminate].
     cbn[step evalE evalArgs evalBin bind heap setHeap locals localsInit nth]in Run.
     match type of Run with
     |context[invoke ?program ?interpreter name[base;record;add index(W 1)]?start]=>
       change interpreter with(exec p fuel)in Run;
       destruct(invoke p(exec p fuel)name[base;record;add index(W 1)]start)as[[returned after]|error]eqn:Call;cbn[bind]in Run;[|discriminate];
       destruct(IH base record(add index(W 1))start returned after Lookup Call)as[Returned After];subst returned after
     end.
     cbn[setLocs setLoc locals heap hd tl step evalE evalArgs bind retVal Nat.eqb]in Run.
     injection Run as Values Final;subst values final.
     assert(Count:Z.to_nat(U(width)-U index)=Datatypes.S(Z.to_nat(U(width)-U(add index(W 1)))))by(exact(hoist_zero_count(width)index Done)).
     rewrite Count;cbn[recordCopyMemory];rewrite Value;split;reflexivity.
Qed.
End AguaLPrepBackRecord.
Print Assumptions AguaLPrepBackRecord.execution.
