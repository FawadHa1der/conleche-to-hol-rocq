(** The parallel value result commits to exactly the serial install step,
    with its full error and original fold position. Fresh guard state is
    executed and discarded exactly as in the source worker. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CachedState CachedInstallDriver CachedPending CoreNative SourceTrustStage SourceIndex
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticGuards SourceDiagnosticInstall SourceDiagnosticInstallFold
 SourceDiagnosticFailure SourceDiagnosticValueInstall SourceDeferredView SourceWorkerView SourcePins.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticValueSerial.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module I:=SourceDiagnosticInstall.
Module V:=SourceDiagnosticValueInstall.
Module D:=CachedInstallDriver.
Module F:=SourceDiagnosticFailure.
Theorem guards_state fe cv val s:I.valueGuards fe cv val s=
 R.bind(V.guards fe cv val)(fun _=>R.ret(tt,CachedState.flushed s)).
Proof.
 unfold I.valueGuards,V.guards,S.bind,S.flush,S.lift.
 destruct(SourceDiagnosticGuards.header fe cv)as[e|[]];[reflexivity|].
 destruct(SourceDiagnosticGuards.value fe cv val)as[e|[]];reflexivity.
Qed.
Definition drop immediate i fe pend d:=match I.step immediate i fe pend d CachedState.empty with
 |inl e=>inl e|inr((next,ps),_)=>inr(next,ps)end.
Definition attach i fe pend r:=R.bind r(fun pair=>R.ret(SourceIndex.push fe(fst pair),
   pend++[CachedPending.mkPending(snd pair)i(SourceIndex.visibleBelow fe)])).
Theorem serial immediate i fe pend d r:V.valueStep fe d=Some r->drop immediate i fe pend d=attach i fe pend r.
Proof.
 destruct d as[cv|cv val hint|cv val|cv val|kind|block np|kind cv];cbn[V.valueStep];try discriminate.
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames)eqn:Native;[discriminate|].
   intro Same;injection Same;intro;subst r;unfold drop;cbn[I.step];rewrite Native.
   unfold S.bind;rewrite guards_state;unfold attach;destruct(V.guards fe cv val)as[e|[]];reflexivity.
 - intro Same;injection Same;intro;subst r;unfold drop;cbn[I.step S.bind S.flush].
   unfold S.lift,attach;destruct(SourceDiagnosticGuards.header fe cv)as[e|[]];reflexivity.
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames)eqn:Native;[discriminate|].
   intro Same;injection Same;intro;subst r;unfold drop;cbn[I.step];rewrite Native.
   unfold S.bind;rewrite guards_state;unfold attach;destruct(V.guards fe cv val)as[e|[]];reflexivity.
Qed.
Theorem at_view immediate i fe pend W d r:
 (forall n,SourceIndex.find W n=SourceIndex.find fe n)->V.valueStep W d=Some r->
 drop immediate i fe pend d=attach i fe pend r.
Proof. intros Same Value;apply serial;rewrite<-(V.same W fe Same);exact Value. Qed.
Theorem commit immediate hash B slots fe i pend d ci vg:
 SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 V.valueStep(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d=Some(inr(ci,vg))->
 SourceDiagnosticInstallFold.declStep immediate(D.mkAccumulator i fe pend)d=
 inr(D.mkAccumulator(S i)(SourceIndex.push fe ci)(pend++[CachedPending.mkPending vg i(SourceIndex.visibleBelow fe)])).
Proof.
 intros Agree Pin Value;destruct(SourceWorkerView.agrees hash B slots fe Agree)as[Find _].
 pose proof(at_view immediate i fe pend _ d _ Find Value)as Step.
 unfold SourceDiagnosticInstallFold.declStep;rewrite Pin;cbn[D.position D.environment D.pendingChecks].
 unfold drop,attach in Step;cbn[R.bind R.ret fst snd]in Step.
 destruct(I.step immediate i fe pend d CachedState.empty)as[e|[[next ps]st]];[discriminate|].
 injection Step;intros;subst;reflexivity.
Qed.
Theorem commit_error immediate hash B slots fe i pend d error:
 SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 V.valueStep(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d=Some(inl error)->
 SourceDiagnosticInstallFold.declStep immediate(D.mkAccumulator i fe pend)d=inl(F.CheckFailure error i).
Proof.
 intros Agree Pin Value;destruct(SourceWorkerView.agrees hash B slots fe Agree)as[Find _].
 pose proof(at_view immediate i fe pend _ d _ Find Value)as Step.
 unfold SourceDiagnosticInstallFold.declStep;rewrite Pin;cbn[D.position D.environment D.pendingChecks].
 unfold drop,attach in Step;cbn[R.bind]in Step.
 destruct(I.step immediate i fe pend d CachedState.empty)as[e|[[next ps]st]];[injection Step;intro;subst;reflexivity|discriminate].
Qed.
End SourceDiagnosticValueSerial.
Print Assumptions SourceDiagnosticValueSerial.commit.
Print Assumptions SourceDiagnosticValueSerial.commit_error.
