(** Phase A never removes a pending record. Thus a successful final
    phase-B walk checks every record appended at its installation point. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreKnot CachedState CachedDeclarationChecks CachedPending CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPendingPreservation.
Import BlockInstallation CachedState CachedDeclarationChecks.
Local Opaque CoreKnot.checkFuel.
Lemma kept:forall immediate fe pend d s fe' pend' out,
  CachedInstallDriver.keep immediate fe pend d s=ret((fe',pend'),out)->pend'=pend.
Proof.
  intros;unfold CachedInstallDriver.keep in H;apply bind_run in H as[next[post[hi h]]];inversion h;reflexivity.
Qed.
Theorem step:forall immediate i fe pend d s fe' pend' out,
  CachedInstallDriver.step immediate i fe pend d s=ret((fe',pend'),out)->forall pc,In pc pend->In pc pend'.
Proof.
  intros immediate i fe pend d s fe' pend' out hr pc hin.
  assert(hkeep:forall d,CachedInstallDriver.keep immediate fe pend d s=ret((fe',pend'),out)->In pc pend').
  { intros decl h;rewrite(kept immediate fe pend decl s fe' pend' out h);exact hin. }
  destruct d;cbn[CachedInstallDriver.step]in hr.
  - eapply hkeep;exact hr.
  - destruct(Name_mem(cv_name val)CoreNative.CoreNative.natOpNames ||Name_mem(cv_name val)CoreNative.CoreNative.natDivModNames).
    + eapply hkeep;exact hr.
    + apply bind_run in hr as[[][post[hg hr]]];inversion hr;subst pend';apply in_or_app;left;exact hin.
  - apply bind_run in hr as[[][post[hf hr]]];apply bind_run in hr as[[][post'[hh hr]]];
      inversion hr;subst pend';apply in_or_app;left;exact hin.
  - destruct(Name_mem(cv_name val)SourceTrustStage.SourceTrustStage.reduceOpNames).
    + eapply hkeep;exact hr.
    + apply bind_run in hr as[[][post[hg hr]]];inversion hr;subst pend';apply in_or_app;left;exact hin.
  - eapply hkeep;exact hr.
  - eapply hkeep;exact hr.
  - eapply hkeep;exact hr.
Qed.
Theorem declaration:forall immediate p d next,CachedInstallDriver.declStep immediate p d=inr next->
  forall pc,In pc(CachedInstallDriver.pendingChecks p)->In pc(CachedInstallDriver.pendingChecks next).
Proof.
  intros immediate[i fe pend]d next hr pc hin;unfold CachedInstallDriver.declStep in hr.
  cbn[CachedInstallDriver.position CachedInstallDriver.environment CachedInstallDriver.pendingChecks]in hr,hin.
  destruct(SourcePins.SourcePins.andPinOk d);[|discriminate].
  destruct(CachedInstallDriver.step immediate i fe pend d empty)as[e|[[fe' pend']out]]eqn:hs;[discriminate|].
  inversion hr;subst next;cbn[CachedInstallDriver.pendingChecks];eapply step;[exact hs|exact hin].
Qed.
Theorem install:forall ds immediate p out,CachedInstallDriver.install immediate ds p=inr out->
  forall pc,In pc(CachedInstallDriver.pendingChecks p)->In pc(CachedInstallDriver.pendingChecks out).
Proof.
  induction ds as[|d ds ih];intros immediate p out hr pc hin;[inversion hr;subst out;exact hin|].
  cbn[CachedInstallDriver.install]in hr;destruct(CachedInstallDriver.declStep immediate p d)as[e|next]eqn:hs;[discriminate|].
  apply(ih immediate next out hr pc);exact(declaration immediate p d next hs pc hin).
Qed.
Theorem checked:forall mode fe pcs pc,CachedPending.walk mode fe pcs=inr tt->In pc pcs->
  exists out,CachedPending.check mode fe pc empty=ret(tt,out).
Proof.
  intros mode fe pcs pc hr hin;apply CachedPending.walk_success in hr;apply Forall_forall with(x:=pc)in hr;assumption.
Qed.
End CachedPendingPreservation.
Print Assumptions CachedPendingPreservation.install.
Print Assumptions CachedPendingPreservation.checked.
