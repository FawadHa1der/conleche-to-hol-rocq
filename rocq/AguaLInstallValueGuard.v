(** Source-only draft: the conditional value-guard step retains the exact
    record and top via the computed call closure, and changes only local5. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLErecPreserved.
From ConLeche Require Import AguaLErecProtection.
From ConLeche Require Import AguaLErecProtectionCalls.
From ConLeche Require Import AguaLInstallValueCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
 AguaLErecPreserved AguaLErecProtection AguaLErecProtectionCalls AguaLInstallValueCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallValueGuard.
Local Opaque U W add ld64 invoke.
Theorem normal_locals p interpreter name s signal final:
 step p interpreter(ivGuard name)s=Ok(signal,final)->
 signal=Normal/\forall query,query<>5%nat->locals final query=locals s query.
Proof.
 intro Run;cbn[ivGuard step evalC evalE evalCmp bind]in Run.
 destruct(X64Words.eqb(locals s 3%nat)(W 1))eqn:Kind;
  cbn[negb step evalE evalArgs evalBin bind]in Run.
 - injection Run as Signal Final;subst;split;[reflexivity|intros;reflexivity].
 - destruct(ld64(heap s)(tier0 136)(add(locals s 4%nat)(W 5)))as[value|error]eqn:Value;
    cbn[bind]in Run;[|discriminate].
   destruct(invoke p interpreter name[locals s 1%nat;add(locals s 4%nat)(W 1);value]s)
    as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate].
   injection Run as Signal Final;subst;split;[reflexivity|].
   intros query Other;change(locals(setLocs after[5%nat]values)query=locals s query).
   rewrite setLocs_out.
   + rewrite(@invoke_locals p interpreter name _ s values after Call);reflexivity.
   + intros[Equal|[]];congruence.
Qed.
Theorem frame calls p fuel name s signal final:
 Closed calls p->calls name=true->step p(exec p fuel)(ivGuard name)s=Ok(signal,final)->
 ErecPreserved(heap s)(heap final).
Proof.
 intros Closure Selected Run.
 eapply(protected_step calls p(exec p fuel)Closure(protected_exec calls p Closure fuel)
  (ivGuard name)s signal final).
 - cbn[ivGuard protects];rewrite Selected;reflexivity.
 - exact Run.
Qed.
End AguaLInstallValueGuard.
Print Assumptions AguaLInstallValueGuard.frame.
