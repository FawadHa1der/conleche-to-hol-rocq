(** Exact full constructor-spine certification across equal callbacks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedState CachedCoreCalls CachedIotaCertificates CachedPointwise.
Import ListNotations.
Unset Implicit Arguments.
Module CachedViewIotaCertificates.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem step d next next' dom body acc arg:
 (forall t vs,Same(next t vs)(next' t vs))->
 Same(CachedIotaCertificates.stepI p d next dom body acc arg)(CachedIotaCertificates.stepI q d next' dom body acc arg).
Proof.
 intro Next;unfold CachedIotaCertificates.stepI;apply bind_same;[apply reflexive|intro dom'].
 apply bind_same;[exact(infer p q Calls d arg)|intro ta].
 apply bind_same;[exact(equal p q Calls d ta dom')|intros[]];[apply Next|apply reflexive].
Qed.
Theorem certificates args:forall d ty acc,
 Same(CachedIotaCertificates.certificates p d ty acc args)(CachedIotaCertificates.certificates q d ty acc args).
Proof.
 induction args as[|arg rest IH];intros d ty acc;[apply reflexive|].
 destruct ty;cbn[CachedIotaCertificates.certificates];try apply reflexive.
 - destruct acc;[apply reflexive|];apply bind_same;[apply reflexive|intro ty].
   destruct ty;try apply reflexive;apply step;intros;apply IH.
 - apply step;intros;apply IH.
Qed.
Theorem full d ty args:Same(CachedIotaCertificates.fullI p d ty args)(CachedIotaCertificates.fullI q d ty args).
Proof. apply certificates. Qed.
End Calls.
End CachedViewIotaCertificates.
Print Assumptions CachedViewIotaCertificates.full.
