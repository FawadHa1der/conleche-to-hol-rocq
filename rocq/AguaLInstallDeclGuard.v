(** Successful declaration installation must pass the original And-pin
    guard before entering the real installation action. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallDeclGuard.
Definition stepBody guardName actionName:=
 Seq(Call[2%nat]guardName[Var 0])
 (Seq(Ite(Compare Eq(Var 2)(Const(W 0)))(Stop(Const(W 165)))Skip)
 (Seq(Call[3%nat]actionName[Var 0;Var 1])(Return[Var 3]))).
Definition stepFunction guardName actionName:=FunDecl 2 4(stepBody guardName actionName).
Local Opaque U W add eqb.
Theorem execution p fuel stepName guardName actionName index accumulator s values final:
 lookup p stepName=Some(stepFunction guardName actionName)->
 invoke p(exec p fuel)stepName[index;accumulator]s=Ok(values,final)->
 exists k guardStart checked middle actionStart returned last,
 fuel=Datatypes.S k/\heap guardStart=heap s/\
 invoke p(exec p k)guardName[index]guardStart=Ok(checked,middle)/\hd(W 0)checked<>W 0/\
 heap actionStart=heap middle/\
 invoke p(exec p k)actionName[index;accumulator]actionStart=Ok(returned,last)/\
 values=[hd(W 0)returned]/\heap final=heap last/\locals final=locals s.
Proof.
 intros Lookup Run;destruct fuel as[|fuel].
 - unfold invoke in Run;rewrite Lookup in Run;discriminate.
 - unfold invoke at 1 in Run;rewrite Lookup in Run.
   cbn[stepFunction body exec stepBody step evalArgs evalE bind locals localsInit nth heap]in Run.
   match type of Run with
   |context[invoke p ?interpreter guardName[index]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)guardName[index]start)as[[checked middle]|error]eqn:Guard;
     cbn[bind]in Run;[|discriminate];
     pose proof(@invoke_locals p(exec p fuel)guardName _ start checked middle Guard)as GuardLocals
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalC evalE evalCmp evalArgs bind]in Run.
   destruct(eqb(hd(W 0)checked)(W 0))eqn:Zero;cbn[step evalE evalArgs setLocs setLoc locals hd tl Nat.eqb bind]in Run;[discriminate|].
   assert(Nonzero:hd(W 0)checked<>W 0)by(intro Equal;rewrite Equal,eqb_refl in Zero;discriminate).
   rewrite GuardLocals in Run;cbn[locals localsInit nth]in Run.
   match type of Run with
   |context[invoke p ?interpreter actionName[index;accumulator]?start]=>
     change interpreter with(exec p fuel)in Run;
     destruct(invoke p(exec p fuel)actionName[index;accumulator]start)as[[returned last]|error]eqn:Action;
     cbn[bind]in Run;[|discriminate]
   end.
   cbn[setLocs setLoc locals hd tl Nat.eqb step evalE evalArgs bind retVal heap]in Run.
   injection Run as Values Final;subst values final.
   exists fuel,(State(heap s)(localsInit[index;accumulator])),checked,middle,
    (setLocs middle[2%nat]checked),returned,last.
   split;[reflexivity|split;[reflexivity|split;[exact Guard|split;[exact Nonzero|split;[reflexivity|split;[exact Action|]]]]]].
   repeat split;reflexivity.
Qed.
End AguaLInstallDeclGuard.
Print Assumptions AguaLInstallDeclGuard.execution.
