(** The literal installation dispatcher performs one declaration action and
    passes its returned accumulator to the actual recursive fold call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallFoldNext.
Definition goBody nextName:=
 Seq(Ite(Compare Eq(Var 0)(Var 1))(Return[Var 2])Skip)
 (Seq(Call[3%nat]nextName[Var 0;Var 1;Var 2])(Return[Var 3])).
Definition goFunction nextName:=FunDecl 3 4(goBody nextName).
Definition nextBody goName stepName:=
 Seq(Call[3%nat]stepName[Var 0;Var 2])
 (Seq(Call[4%nat]goName[Binary BAdd(Var 0)(Const(W 1));Var 1;Var 3])(Return[Var 4])).
Definition nextFunction goName stepName:=FunDecl 3 5(nextBody goName stepName).
Local Opaque U W add eqb.
Theorem execution p fuel nextName goName stepName index limit accumulator s values final:
 lookup p nextName=Some(nextFunction goName stepName)->
 invoke p(exec p fuel)nextName[index;limit;accumulator]s=Ok(values,final)->
 exists k stepStart stepValues middle goStart returned last,
 fuel=Datatypes.S k/\heap stepStart=heap s/\
 invoke p(exec p k)stepName[index;accumulator]stepStart=Ok(stepValues,middle)/\
 heap goStart=heap middle/\
 invoke p(exec p k)goName[add index(W 1);limit;hd(W 0)stepValues]goStart=Ok(returned,last)/\
 values=[hd(W 0)returned]/\heap final=heap last/\locals final=locals s.
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[nextFunction body exec nextBody step evalArgs evalE bind locals localsInit nth heap]in Run.
   match type of Run with
   |context[invoke p ?interpreter stepName[index;accumulator]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)stepName[index;accumulator]start)as[[stepValues middle]|error]eqn:Step;
     cbn[bind]in Run;[|discriminate];
     pose proof(@invoke_locals p(exec p fuel)stepName _ start stepValues middle Step)as StepLocals
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs evalBin bind]in Run.
   rewrite StepLocals in Run;cbn[locals localsInit nth]in Run.
   match type of Run with
   |context[invoke p ?interpreter goName[add index(W 1);limit;hd(W 0)stepValues]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)goName[add index(W 1);limit;hd(W 0)stepValues]start)
       as[[returned last]|error]eqn:Call;cbn[bind]in Run;[|discriminate]
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs bind retVal heap]in Run.
   injection Run as Values Final;subst values final.
   exists fuel,(State(heap s)(localsInit[index;limit;accumulator])),stepValues,middle,
    (setLocs middle[3%nat]stepValues),returned,last.
   split;[reflexivity|split;[reflexivity|split;[exact Step|split;[reflexivity|split;[exact Call|]]]]].
   repeat split;reflexivity.
Qed.
End AguaLInstallFoldNext.
Print Assumptions AguaLInstallFoldNext.execution.
