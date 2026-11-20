(** The actual phase-A step with diagnostic-preserving guards. Every
    nonseparable declaration still uses the immediate checker argument;
    its erasure is computed, not an assumed successful callback. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreNative SourceIndex SourceTrustStage SourceCheckerSplit CachedInstallDriver
 CachedState CachedDeclarationChecks CachedIndexedValues SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticGuards.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticInstall.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Definition Immediate:=SourceIndex.Indexed->Declaration->S.CheckCM SourceIndex.Indexed.
Definition eraseImmediate(immediate:Immediate):CachedInstallDriver.Immediate:=fun fe d=>S.erase(immediate fe d).
Definition valueGuards fe cv val:=S.bind S.flush(fun _=>
 S.bind(S.lift(SourceDiagnosticGuards.header fe cv))(fun _=>S.lift(SourceDiagnosticGuards.value fe cv val))).
Definition keep(immediate:Immediate)fe(pend:list CachedPending.CachedPending.Pending)d:=S.bind(immediate fe d)(fun next=>S.ret(next,pend)).
Definition step(immediate:Immediate)i fe pend(d:Declaration):S.CheckCM(SourceIndex.Indexed*list CachedPending.CachedPending.Pending):=
 match d with
 |DeclDefn cv val hint=>if Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames then keep immediate fe pend d else
 S.bind(valueGuards fe cv val)(fun _=>S.ret(SourceIndex.push fe(CIDefn cv val hint),pend++[CachedInstallDriver.pending SourceCheckerSplit.DefinitionValue cv val i fe]))
 |DeclThm cv val=>S.bind S.flush(fun _=>S.bind(S.lift(SourceDiagnosticGuards.header fe cv))(fun _=>
 S.ret(SourceIndex.push fe(CIThm cv),pend++[CachedInstallDriver.pending SourceCheckerSplit.TheoremValue cv val i fe])))
 |DeclOpaque cv val=>if Name_mem(cv_name cv)SourceTrustStage.reduceOpNames then keep immediate fe pend d else
 S.bind(valueGuards fe cv val)(fun _=>S.ret(SourceIndex.push fe(CIAxiom cv),pend++[CachedInstallDriver.pending SourceCheckerSplit.OpaqueValue cv val i fe]))
 |_=>keep immediate fe pend d end.
Lemma header_refines fe cv:S.Refines(S.lift(SourceDiagnosticGuards.header fe cv))(CachedDeclarationChecks.lift(CachedIndexedValues.header fe cv)).
Proof. intro s;unfold CachedDeclarationChecks.lift;rewrite <-SourceDiagnosticGuards.header_erase;apply S.lift_refines. Qed.
Lemma value_refines fe cv val:S.Refines(S.lift(SourceDiagnosticGuards.value fe cv val))(CachedDeclarationChecks.lift(CachedIndexedValues.valueGuards fe cv val)).
Proof. intro s;unfold CachedDeclarationChecks.lift;rewrite <-SourceDiagnosticGuards.value_erase;apply S.lift_refines. Qed.
Theorem guards_refine fe cv val:S.Refines(valueGuards fe cv val)(CachedInstallDriver.valueGuards fe cv val).
Proof.
 unfold valueGuards,CachedInstallDriver.valueGuards;apply S.bind_refines;[apply S.flush_refines|intro].
 apply S.bind_refines;[apply header_refines|intro;apply value_refines].
Qed.
Theorem keep_refines immediate fe pend d:S.Refines(keep immediate fe pend d)(CachedInstallDriver.keep(eraseImmediate immediate)fe pend d).
Proof. unfold keep,CachedInstallDriver.keep;apply S.bind_refines;[intro s;reflexivity|intro;apply S.ret_refines]. Qed.
Theorem step_refines immediate i fe pend d:S.Refines(step immediate i fe pend d)(CachedInstallDriver.step(eraseImmediate immediate)i fe pend d).
Proof.
 destruct d;cbn[step CachedInstallDriver.step];try apply keep_refines.
 - destruct(Name_mem(cv_name val)CoreNative.CoreNative.natOpNames||Name_mem(cv_name val)CoreNative.CoreNative.natDivModNames);[apply keep_refines|].
   apply S.bind_refines;[apply guards_refine|intro;apply S.ret_refines].
 - apply S.bind_refines;[apply S.flush_refines|intro;apply S.bind_refines;[apply header_refines|intro;apply S.ret_refines]].
 - destruct(Name_mem(cv_name val)SourceTrustStage.reduceOpNames);[apply keep_refines|].
   apply S.bind_refines;[apply guards_refine|intro;apply S.ret_refines].
Qed.
End SourceDiagnosticInstall.
Print Assumptions SourceDiagnosticInstall.guards_refine.
Print Assumptions SourceDiagnosticInstall.step_refines.
