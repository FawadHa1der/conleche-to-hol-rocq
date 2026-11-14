(** Finite execution model of read_nat's real checked scalar fallback.
    Arithmetic and cursor increments retain their finite-word operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadNatCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadNatCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatScalar.
Definition decimalStep m index acc:=add(mul acc(W 10))
 (evalBin BAnd(sub(W(UB(getD(B 0)(bytes m 243)(U index))))(W 48))(W 255)).
Fixpoint readScalar fuel m index ending acc:=match fuel with
 |O=>None|Datatypes.S fuel=>if U ending<=?U index then Some acc
 else readScalar fuel m(add index(W 1))ending(decimalStep m index acc)end.
Local Opaque word byte U W B UB add sub mul evalBin.
Theorem read_nat_iteration p k state signal final :
 step p k readNatLoopBody state=Ok(signal,final) ->
 heap final=heap state /\ locals final 1=locals state 1 /\
 if U(locals state 1)<=?U(locals state 0) then signal=Returned[locals state 2]
 else signal=Normal /\ locals final 0=add(locals state 0)(W 1) /\
 locals final 2=decimalStep(heap state)(locals state 0)(locals state 2).
Proof.
 intro Run;cbn[readNatLoopBody decimalStepExpr step evalC evalE evalCmp evalArgs bind]in Run.
 destruct(U(locals state 1)<=?U(locals state 0))eqn:Done;
 cbn[step evalE evalArgs bind setLoc locals heap Nat.eqb]in Run.
 - injection Run as Signal Output;subst signal final;repeat split;reflexivity.
 - unfold ld8 in Run;destruct(getZ(bytes(heap state)243)(U(locals state 0)))as[b|]eqn:Read;
   cbn[checked mapResult bind step evalE evalArgs setLoc locals heap Nat.eqb]in Run;[|discriminate].
   injection Run as Signal Output;subst signal final;repeat split;try reflexivity.
   unfold decimalStep,getD;rewrite Read;reflexivity.
Qed.
Theorem read_nat_scalar p : forall fuel state signal final,
 exec p fuel readNatLoop state=Ok(signal,final) ->
 exists value,readScalar fuel(heap state)(locals state 0)(locals state 1)(locals state 2)=Some value /\
 signal=Returned[value] /\ heap final=heap state /\ locals final 1=locals state 1.
Proof.
 induction fuel as[|fuel IH];intros state signal final Run;[discriminate|].
 change(step p(exec p fuel)readNatLoop state=Ok(signal,final))in Run.
 unfold readNatLoop in Run;cbn[step evalC evalE evalCmp X64Words.eqb bind]in Run.
 change(U(W 0)=?U(W 0))with true in Run;cbn[bind]in Run.
 destruct(step p(exec p fuel)readNatLoopBody state)as[[r mid]|error]eqn:Step;cbn[bind]in Run;[|discriminate].
 destruct(read_nat_iteration p(exec p fuel)state r mid Step)as[Memory[Ending Result]].
 cbn[readScalar];destruct(U(locals state 1)<=?U(locals state 0))eqn:Done.
 - subst r;cbn[bind]in Run;injection Run as Signal Output;subst signal final.
   exists(locals state 2);repeat split;assumption||reflexivity.
 - destruct Result as[Normal[Index Acc]];subst r;cbn[bind]in Run.
   change(exec p fuel readNatLoop mid=Ok(signal,final))in Run.
   destruct(IH mid signal final Run)as[value[Model[Signal[Final End]]]].
   rewrite Memory,Index,Ending,Acc in Model;exists value;split;[exact Model|split;[exact Signal|]].
   split;[rewrite Final;exact Memory|rewrite End;exact Ending].
Qed.
Print Assumptions read_nat_scalar.
End AguaLFrontReadNatScalar.
