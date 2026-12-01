(** A complete recursive checker execution remains exact in every later
    actual promise history. The full result includes errors and successor
    caches; no canonical resolved prefix or recursive-slot premise is used. *)
From ConLeche Require Import Syntax SourceIndex CachedState SourceWorkerView
 SourceDiagnosticState SourceDiagnosticResult SourceDiagnosticCore SourceDiagnosticExecutable
 SourcePromiseState SourcePromiseCore SourcePromiseExecutable SourcePromiseQueryProgram SourcePromiseQueryStability
 SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePromiseArrayHistory.
Unset Implicit Arguments.
Module SourcePromiseCoreRun.
Module S:=SourcePromiseState.
Module C:=SourcePromiseCore.
Module X:=SourcePromiseExecutable.
Module D:=SourceDiagnosticCore.
Module DX:=SourceDiagnosticExecutable.
Module R:=SourceDiagnosticResult.
Module Q:=SourcePromiseQueryProgram.
Module H:=SourcePromiseArrayHistory.
Module L:=SourceDeferredPromiseLookup.
Module T:=SourceDeferredPromiseTrace.
Definition view hash base out below:=SourceWorkerView.make hash base(T.snapshot out)below.
Theorem stable A(check:S.CheckCM A)(source:SourceIndex.Indexed->SourceDiagnosticState.CheckCM A)
 hash base below cache states events result mid out:
 (forall fe,S.Same fe check(source fe))->
 Q.Runs hash base below (R.Result(A*CachedState.CState))(check cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->source(view hash base out below)cache=result.
Proof.
 intros Same Run Good Later;rewrite<-Same;unfold S.interpret,view.
 transitivity(Q.interpret (R.Result(A*CachedState.CState))(check cache)
 (SourceDeferredBase.find hash base(T.snapshot out)below)(SourceDeferredBase.findTable hash base(T.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply SourcePromiseQueryStability.completed;[exact Run|exact Good|exact Later].
Qed.
Theorem whnfCore_stable mode fuel cheap d e hash base below cache states events result mid out:
 Q.Runs hash base below (R.Result(Expr*CachedState.CState))(C.whnfCore(X.knot mode fuel)cheap d e cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->
 D.whnfCore(DX.knot mode(view hash base out below)fuel)cheap d e cache=result.
Proof.
 intros Run Good Later;eapply(stable Expr (C.whnfCore(X.knot mode fuel)cheap d e)
 (fun fe=>D.whnfCore(DX.knot mode fe fuel)cheap d e));[|exact Run|exact Good|exact Later].
 intro fe;apply(C.related_whnfCore fe _ _(X.knot_related fuel mode fe)).
Qed.
Theorem whnf_stable mode fuel d e hash base below cache states events result mid out:
 Q.Runs hash base below (R.Result(Expr*CachedState.CState))(C.whnf(X.knot mode fuel)d e cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->
 D.whnf(DX.knot mode(view hash base out below)fuel)d e cache=result.
Proof.
 intros Run Good Later;eapply(stable Expr (C.whnf(X.knot mode fuel)d e)
 (fun fe=>D.whnf(DX.knot mode fe fuel)d e));[|exact Run|exact Good|exact Later].
 intro fe;apply(C.related_whnf fe _ _(X.knot_related fuel mode fe)).
Qed.
Theorem infer_stable mode fuel d e hash base below cache states events result mid out:
 Q.Runs hash base below (R.Result(Expr*CachedState.CState))(C.infer(X.knot mode fuel)d e cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->
 D.infer(DX.knot mode(view hash base out below)fuel)d e cache=result.
Proof.
 intros Run Good Later;eapply(stable Expr (C.infer(X.knot mode fuel)d e)
 (fun fe=>D.infer(DX.knot mode fe fuel)d e));[|exact Run|exact Good|exact Later].
 intro fe;apply(C.related_infer fe _ _(X.knot_related fuel mode fe)).
Qed.
Theorem defeq_stable mode fuel d a b hash base below cache states events result mid out:
 Q.Runs hash base below (R.Result(bool*CachedState.CState))(C.defeq(X.knot mode fuel)d a b cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->
 D.defeq(DX.knot mode(view hash base out below)fuel)d a b cache=result.
Proof.
 intros Run Good Later;eapply(stable bool (C.defeq(X.knot mode fuel)d a b)
 (fun fe=>D.defeq(DX.knot mode fe fuel)d a b));[|exact Run|exact Good|exact Later].
 intro fe;apply(C.related_defeq fe _ _(X.knot_related fuel mode fe)).
Qed.
Theorem defeqE_stable mode fuel d a b hash base below cache states events result mid out:
 Q.Runs hash base below (R.Result(bool*CachedState.CState))(C.defeqE(X.knot mode fuel)d a b cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->
 D.defeqE(DX.knot mode(view hash base out below)fuel)d a b cache=result.
Proof.
 intros Run Good Later;eapply(stable bool (C.defeqE(X.knot mode fuel)d a b)
 (fun fe=>D.defeqE(DX.knot mode fe fuel)d a b));[|exact Run|exact Good|exact Later].
 intro fe;apply(C.related_defeqE fe _ _(X.knot_related fuel mode fe)).
Qed.
Theorem inferIO_stable mode fuel d e hash base below cache states events result mid out:
 Q.Runs hash base below (R.Result(Expr*CachedState.CState))(C.inferIO(X.knot mode fuel)d e cache)states events result mid->
 H.Good L.Slot states->H.Runs L.Slot mid out->
 D.inferIO(DX.knot mode(view hash base out below)fuel)d e cache=result.
Proof.
 intros Run Good Later;eapply(stable Expr (C.inferIO(X.knot mode fuel)d e)
 (fun fe=>D.inferIO(DX.knot mode fe fuel)d e));[|exact Run|exact Good|exact Later].
 intro fe;apply(C.related_inferIO fe _ _(X.knot_related fuel mode fe)).
Qed.
End SourcePromiseCoreRun.
Print Assumptions SourcePromiseCoreRun.stable.
Print Assumptions SourcePromiseCoreRun.infer_stable.
Print Assumptions SourcePromiseCoreRun.defeqE_stable.
