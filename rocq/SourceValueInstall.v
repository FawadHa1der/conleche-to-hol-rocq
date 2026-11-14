(** Source valueStep and its exact serial installStepC correspondence.
    The fresh cached guard state is executed, then discarded by the worker. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourceTrustStage SourceCheckerSplit SourcePins
 CachedState CachedDeclarationChecks CachedIndexedValues CachedPending CachedInstallDriver CachedViewGuards
 SourceDeferredView SourceWorkerView.
Import ListNotations.
Unset Implicit Arguments.
Module SourceValueInstall.
Import BlockInstallation CachedState.
Definition guards fe cv val:Result unit:=
 bind(CachedIndexedValues.header fe cv)(fun _=>CachedIndexedValues.valueGuards fe cv val).
Definition group kind cv val:=SourceCheckerSplit.mkValueGroup kind cv val.
Definition valueStep fe d:option(Result(ConstantInfo*SourceCheckerSplit.ValueGroup)):=match d with
 |DeclDefn cv val hint=>if Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames
   then None else Some(bind(guards fe cv val)(fun _=>ret(CIDefn cv val hint,group SourceCheckerSplit.DefinitionValue cv val)))
 |DeclThm cv val=>Some(bind(CachedIndexedValues.header fe cv)(fun _=>ret(CIThm cv,group SourceCheckerSplit.TheoremValue cv val)))
 |DeclOpaque cv val=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then None
   else Some(bind(guards fe cv val)(fun _=>ret(CIAxiom cv,group SourceCheckerSplit.OpaqueValue cv val)))
 |_=>None end.
Theorem guard_state fe cv val s:CachedInstallDriver.valueGuards fe cv val s=
 bind(guards fe cv val)(fun _=>ret(tt,flushed s)).
Proof.
 unfold CachedInstallDriver.valueGuards,guards,bindC,flushC,CachedDeclarationChecks.lift.
 destruct(CachedIndexedValues.header fe cv)as[e|[]];[reflexivity|].
 destruct(CachedIndexedValues.valueGuards fe cv val)as[e|[]];reflexivity.
Qed.
Theorem guards_same a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->forall cv val,guards a cv val=guards b cv val.
Proof. intros Same cv val;unfold guards;rewrite(CachedViewGuards.header a b Same),(CachedViewGuards.value a b Same);reflexivity. Qed.
Theorem value_same a b:(forall n,SourceIndex.find a n=SourceIndex.find b n)->forall d,valueStep a d=valueStep b d.
Proof.
 intros Same d;destruct d;cbn[valueStep];try reflexivity.
 - rewrite(guards_same a b Same);reflexivity.
 - rewrite(CachedViewGuards.header a b Same);reflexivity.
 - rewrite(guards_same a b Same);reflexivity.
Qed.
Definition drop immediate i fe pend d:=match CachedInstallDriver.step immediate i fe pend d empty with
 |inl e=>inl e|inr((next,ps),_)=>inr(next,ps)end.
Definition attach i fe pend(r:Result(ConstantInfo*SourceCheckerSplit.ValueGroup)):=
 bind r(fun pair=>ret(SourceIndex.push fe(fst pair),pend++[CachedPending.mkPending(snd pair)i(SourceIndex.visibleBelow fe)])).
Theorem serial immediate i fe pend d r:valueStep fe d=Some r->drop immediate i fe pend d=attach i fe pend r.
Proof.
 destruct d as[cv|cv val hint|cv val|cv val|kind|block np|kind cv];cbn[valueStep];try discriminate.
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames)eqn:Native;[discriminate|].
   intro Same;injection Same;intro;subst r;unfold drop;cbn[CachedInstallDriver.step];rewrite Native.
   unfold bindC;rewrite guard_state;unfold attach;destruct(guards fe cv val)as[e|[]];reflexivity.
 - intro Same;injection Same;intro;subst r;unfold drop;cbn[CachedInstallDriver.step bindC flushC].
   unfold CachedDeclarationChecks.lift,attach;destruct(CachedIndexedValues.header fe cv)as[e|[]];reflexivity.
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames)eqn:Native;[discriminate|].
   intro Same;injection Same;intro;subst r;unfold drop;cbn[CachedInstallDriver.step];rewrite Native.
   unfold bindC;rewrite guard_state;unfold attach;destruct(guards fe cv val)as[e|[]];reflexivity.
Qed.
Theorem at_view immediate i fe pend W d r:
 (forall n,SourceIndex.find W n=SourceIndex.find fe n)->valueStep W d=Some r->
 drop immediate i fe pend d=attach i fe pend r.
Proof. intros Same Value;apply serial;rewrite<-(value_same W fe Same);exact Value. Qed.
Theorem commit immediate hash B slots fe i pend d ci vg:
 SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 valueStep(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d=Some(ret(ci,vg))->
 CachedInstallDriver.declStep immediate(CachedInstallDriver.mkAccumulator i fe pend)d=
 inr(CachedInstallDriver.mkAccumulator(S i)(SourceIndex.push fe ci)
 (pend++[CachedPending.mkPending vg i(SourceIndex.visibleBelow fe)])).
Proof.
 intros Agree Pin Value;destruct(SourceWorkerView.agrees hash B slots fe Agree)as[Find _].
 pose proof(at_view immediate i fe pend _ d _ Find Value)as Step.
 unfold CachedInstallDriver.declStep;rewrite Pin;cbn[CachedInstallDriver.position CachedInstallDriver.environment CachedInstallDriver.pendingChecks].
 unfold drop,attach in Step;cbn[bind ret fst snd]in Step.
 destruct(CachedInstallDriver.step immediate i fe pend d empty)as[e|[[next ps]st]];[discriminate|].
 injection Step;intros;subst;reflexivity.
Qed.
Theorem commit_error immediate hash B slots fe i pend d e:
 SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 valueStep(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d=Some(inl e)->
 CachedInstallDriver.declStep immediate(CachedInstallDriver.mkAccumulator i fe pend)d=
 inl(CachedPending.CheckFailure e i).
Proof.
 intros Agree Pin Value;destruct(SourceWorkerView.agrees hash B slots fe Agree)as[Find _].
 pose proof(at_view immediate i fe pend _ d _ Find Value)as Step.
 unfold CachedInstallDriver.declStep;rewrite Pin;cbn[CachedInstallDriver.position CachedInstallDriver.environment CachedInstallDriver.pendingChecks].
 unfold drop,attach in Step;cbn[bind]in Step.
 destruct(CachedInstallDriver.step immediate i fe pend d empty)as[err|[[next ps]st]];[injection Step;intro;subst;reflexivity|discriminate].
Qed.
End SourceValueInstall.
Print Assumptions SourceValueInstall.commit.
Print Assumptions SourceValueInstall.commit_error.
