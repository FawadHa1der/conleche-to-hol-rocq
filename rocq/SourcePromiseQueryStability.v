(** A completed query computation remains correct in every later actual
    promise state. This preserves the original query/return order while
    permitting later publication and goodB evaluation to use one common
    final logical view. *)
From ConLeche Require Import SourcePromiseQueryProgram SourceDeferredBase SourceDeferredPromiseLookup
 SourceDeferredPromiseTrace SourcePromiseArrayHistory.
Unset Implicit Arguments.
Module SourcePromiseQueryStability.
Theorem completed hash base below A program states events value mid out:
 SourcePromiseQueryProgram.Runs hash base below A program states events value mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourcePromiseQueryProgram.interpret A program
 (SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)=value.
Proof.
 intros Run Good Later.
 pose proof(SourcePromiseQueryProgram.trace hash base below A program states events value mid Run)as Trace.
 pose proof(proj1(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot states mid
 (SourceDeferredPromiseTrace.progress hash base states events mid Trace)Good))as MidGood.
 eapply SourcePromiseQueryProgram.exact_view;[exact Run|exact Good|].
 eapply SourceDeferredPromiseTrace.earlier;[exact Later|exact MidGood|apply SourceDeferredPromiseTrace.agrees].
Qed.
End SourcePromiseQueryStability.
Print Assumptions SourcePromiseQueryStability.completed.
