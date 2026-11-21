(** Complete WF-operation variant search at equal views. Failed variants
    retain their actual cache updates before the next variant is tried. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticCore SourceDiagnosticWf
 SourceDiagnosticPointwise CachedViewWfPins.
Unset Implicit Arguments.
Module SourceDiagnosticViewWfChecks.
Import SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem certificates c value stmts:forall proofs,
 Same(SourceDiagnosticWf.certificates p a c value stmts proofs)(SourceDiagnosticWf.certificates q b c value stmts proofs).
Proof.
 induction stmts as[|[hyps eqE]rest IH];intros[|proof prest];try apply reflexive.
 cbn[SourceDiagnosticWf.certificates];rewrite(CachedViewWfPins.certificate a b Read).
 destruct(CachedWfPins.CachedWfPins.certGuard b c value hyps eqE proof);[|apply reflexive].
 apply bind_same;[apply(infer p q Calls)|intro ty].
 apply bind_same;[apply(equal p q Calls)|intros[];[apply IH|apply reflexive]].
Qed.
Theorem types pins:Same(SourceDiagnosticWf.types p a pins)(SourceDiagnosticWf.types q b pins).
Proof.
 induction pins as[|[n ty]rest IH];[apply reflexive|].
 cbn[SourceDiagnosticWf.types];rewrite(CachedViewWfPins.type a b Read).
 apply bind_same;[apply(equal p q Calls)|intros[];[exact IH|apply reflexive]].
Qed.
Theorem variant c value ps:Same(SourceDiagnosticWf.variant p a c value ps)(SourceDiagnosticWf.variant q b c value ps).
Proof.
 unfold SourceDiagnosticWf.variant;apply bind_same;[apply types|intros[];[|apply reflexive]].
 apply bind_same;[apply(equal p q Calls)|intros[];[apply certificates|apply reflexive]].
Qed.
Theorem loop c value pins:forall tried,Same(SourceDiagnosticWf.loop p a c value pins tried)(SourceDiagnosticWf.loop q b c value pins tried).
Proof.
 induction pins as[|ps rest IH];intro tried;[apply reflexive|].
 cbn[SourceDiagnosticWf.loop];rewrite(CachedViewWfPins.pin a b Read),(CachedViewWfPins.certificates a b Read).
 destruct(CachedWfPins.CachedWfPins.pinGuard ps b c &&CachedWfPins.CachedWfPins.certsGuard ps b c value)%bool;
 [apply bind_same;[apply variant|intros[];[apply reflexive|apply IH]]|apply IH].
Qed.
Theorem check pins afterA afterB c:(forall n,SourceIndex.find afterA n=SourceIndex.find afterB n)->
 Same(SourceDiagnosticWf.check p pins a afterA c)(SourceDiagnosticWf.check q pins b afterB c).
Proof.
 intro After;unfold SourceDiagnosticWf.check;rewrite(CachedViewWfPins.environment afterA afterB After),After.
 destruct(CachedWfPins.CachedWfPins.envGuard afterB c);[|apply reflexive].
 destruct(SourceIndex.find afterB c)as[ci|];[destruct ci|];try apply reflexive;apply loop.
Qed.
End Calls.
End SourceDiagnosticViewWfChecks.
Print Assumptions SourceDiagnosticViewWfChecks.loop.
Print Assumptions SourceDiagnosticViewWfChecks.check.
