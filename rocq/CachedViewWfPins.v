(** Exact WF-operation pin and certificate guards use only the old and
    post-overlay constant reads. No successful-certificate premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedWfPins CachedViewNatPins CachedViewGuards.
Unset Implicit Arguments.
Module CachedViewWfPins.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem type n:CachedWfPins.typeStored a n=CachedWfPins.typeStored b n.
Proof. unfold CachedWfPins.typeStored;rewrite Read;reflexivity. Qed.
Theorem certificate c value hyps eqE proof:
 CachedWfPins.certGuard a c value hyps eqE proof=CachedWfPins.certGuard b c value hyps eqE proof.
Proof.
 unfold CachedWfPins.certGuard;rewrite !(CachedViewGuards.resolution a b Read).
 rewrite(CachedWfPins.all_equal Expr _ _(CachedViewGuards.resolution a b Read));reflexivity.
Qed.
Theorem environment c:CachedWfPins.envGuard a c=CachedWfPins.envGuard b c.
Proof.
 unfold CachedWfPins.envGuard;rewrite(CachedViewNatPins.guard a b Read),
 (CachedViewNatPins.dependencies a b Read);repeat rewrite Read;reflexivity.
Qed.
Theorem pin ps c:CachedWfPins.pinGuard ps a c=CachedWfPins.pinGuard ps b c.
Proof.
 unfold CachedWfPins.pinGuard;rewrite(CachedViewGuards.resolution a b Read).
 f_equal;apply CachedWfPins.all_equal;intro x;rewrite Read,type,(CachedViewGuards.resolution a b Read);reflexivity.
Qed.
Theorem certificates ps c value:CachedWfPins.certsGuard ps a c value=CachedWfPins.certsGuard ps b c value.
Proof. unfold CachedWfPins.certsGuard;apply CachedWfPins.all_equal;intro x;apply certificate. Qed.
End Reads.
End CachedViewWfPins.
Print Assumptions CachedViewWfPins.environment.
Print Assumptions CachedViewWfPins.certificates.
