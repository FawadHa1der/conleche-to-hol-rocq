(** Exact full constructor-spine certification across equal callbacks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticIotaChecks SourceDiagnosticPointwise.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticViewIotaCertificates.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem step d next next' dom body acc arg:
 (forall t vs,Same(next t vs)(next' t vs))->
 Same(SourceDiagnosticIotaChecks.stepI p d next dom body acc arg)(SourceDiagnosticIotaChecks.stepI q d next' dom body acc arg).
Proof.
 intro Next;unfold SourceDiagnosticIotaChecks.stepI;apply bind_same;[apply reflexive|intro dom'].
 apply bind_same;[exact(infer p q Calls d arg)|intro ta].
 apply bind_same;[exact(equal p q Calls d ta dom')|intros[]];[apply Next|apply reflexive].
Qed.
Theorem certificates args:forall d ty acc,
 Same(SourceDiagnosticIotaChecks.certificates p d ty acc args)(SourceDiagnosticIotaChecks.certificates q d ty acc args).
Proof.
 induction args as[|arg rest IH];intros d ty acc;[apply reflexive|].
 destruct ty;cbn[SourceDiagnosticIotaChecks.certificates];try apply reflexive.
 - destruct acc;[apply reflexive|];apply bind_same;[apply reflexive|intro ty].
   destruct ty;try apply reflexive;apply step;intros;apply IH.
 - apply step;intros;apply IH.
Qed.
Theorem full d ty args:Same(SourceDiagnosticIotaChecks.fullI p d ty args)(SourceDiagnosticIotaChecks.fullI q d ty args).
Proof. apply certificates. Qed.
End Calls.
End SourceDiagnosticViewIotaCertificates.
Print Assumptions SourceDiagnosticViewIotaCertificates.full.
