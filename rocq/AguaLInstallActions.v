(** Literal immediate and deferred installation arms expose actual callee
    invocations and the exact three-word result consumed by install_step. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLInstallStepGoCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLInstallStepGoCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallActions.
Local Opaque exec invoke U W.
Theorem immediate_run p fuel checkName s signal final:
 step p(exec p fuel)(immediate checkName)s=Ok(signal,final)->
 exists values called,
 invoke p(exec p fuel)checkName[locals s 0%nat;locals s 1%nat]s=Ok(values,called)/\
 signal=Returned[hd(W 0)values;W 0;W 0]/\
 final=setLocs called[5%nat]values.
Proof.
 intro Run;cbn[immediate step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)checkName[locals s 0%nat;locals s 1%nat]s)
  as[[values called]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 cbn[step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl bind]in Run.
 injection Run as Signal Final;subst signal final.
 exists values,called;split;[reflexivity|split;reflexivity].
Qed.
Theorem deferred_run p fuel valueName flag kind s signal final:
 step p(exec p fuel)(deferred valueName flag kind)s=Ok(signal,final)->
 exists values called,
 invoke p(exec p fuel)valueName[locals s 0%nat;locals s 1%nat;flag;kind]s=Ok(values,called)/\
 signal=Returned[hd(W 0)values;W 1;hd(W 0)(tl values)]/\
 final=setLocs called[5%nat;7%nat]values.
Proof.
 intro Run;cbn[deferred step evalArgs evalE bind]in Run.
 destruct(invoke p(exec p fuel)valueName[locals s 0%nat;locals s 1%nat;flag;kind]s)
  as[[values called]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
 cbn[step evalArgs evalE setLocs setLoc locals Nat.eqb hd tl bind]in Run.
 injection Run as Signal Final;subst signal final.
 exists values,called;split;[reflexivity|split;reflexivity].
Qed.
End AguaLInstallActions.
Print Assumptions AguaLInstallActions.immediate_run.
Print Assumptions AguaLInstallActions.deferred_run.
