(** Complete WF-operation variant search at equal views. Failed variants
    retain their actual cache updates before the next variant is tried. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedCoreCalls CachedWfChecks
 CachedPointwise CachedViewWfPins.
Unset Implicit Arguments.
Module CachedViewWfChecks.
Import CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem certificates c value stmts:forall proofs,
 Same(CachedWfChecks.certificates p a c value stmts proofs)(CachedWfChecks.certificates q b c value stmts proofs).
Proof.
 induction stmts as[|[hyps eqE]rest IH];intros[|proof prest];try apply reflexive.
 cbn[CachedWfChecks.certificates];rewrite(CachedViewWfPins.certificate a b Read).
 destruct(CachedWfPins.CachedWfPins.certGuard b c value hyps eqE proof);[|apply reflexive].
 apply bind_same;[apply(infer p q Calls)|intro ty].
 apply bind_same;[apply(equal p q Calls)|intros[];[apply IH|apply reflexive]].
Qed.
Theorem types pins:Same(CachedWfChecks.types p a pins)(CachedWfChecks.types q b pins).
Proof.
 induction pins as[|[n ty]rest IH];[apply reflexive|].
 cbn[CachedWfChecks.types];rewrite(CachedViewWfPins.type a b Read).
 apply bind_same;[apply(equal p q Calls)|intros[];[exact IH|apply reflexive]].
Qed.
Theorem variant c value ps:Same(CachedWfChecks.variant p a c value ps)(CachedWfChecks.variant q b c value ps).
Proof.
 unfold CachedWfChecks.variant;apply bind_same;[apply types|intros[];[|apply reflexive]].
 apply bind_same;[apply(equal p q Calls)|intros[];[apply certificates|apply reflexive]].
Qed.
Theorem loop c value pins:Same(CachedWfChecks.loop p a c value pins)(CachedWfChecks.loop q b c value pins).
Proof.
 induction pins as[|ps rest IH];[apply reflexive|].
 cbn[CachedWfChecks.loop];rewrite(CachedViewWfPins.pin a b Read),(CachedViewWfPins.certificates a b Read).
 destruct(CachedWfPins.CachedWfPins.pinGuard ps b c &&CachedWfPins.CachedWfPins.certsGuard ps b c value)%bool;
 [apply bind_same;[apply variant|intros[];[apply reflexive|exact IH]]|exact IH].
Qed.
Theorem check pins afterA afterB c:(forall n,SourceIndex.find afterA n=SourceIndex.find afterB n)->
 Same(CachedWfChecks.check p pins a afterA c)(CachedWfChecks.check q pins b afterB c).
Proof.
 intro After;unfold CachedWfChecks.check;rewrite(CachedViewWfPins.environment afterA afterB After),After.
 destruct(CachedWfPins.CachedWfPins.envGuard afterB c);[|apply reflexive].
 destruct(SourceIndex.find afterB c)as[ci|];[destruct ci|];try apply reflexive;apply loop.
Qed.
End Calls.
End CachedViewWfChecks.
Print Assumptions CachedViewWfChecks.loop.
Print Assumptions CachedViewWfChecks.check.
