(** End-to-end actual general inductive block installation congruence.
    No block-installer, core-call, positivity or generated-rule oracle. *)
From ConLeche Require Import Syntax SourceIndexTwin SourcePushedFrom CachedBlockTail
 CachedPointwise CachedRelRun CachedTwinBlockPass CachedTwinBlockTail.
Unset Implicit Arguments.
Module CachedTwinBlock.
Theorem check mode fuel a b block parts:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedBlockTail.checkBlock mode fuel a block parts)
 (CachedBlockTail.checkBlock mode fuel b block parts).
Proof.
 intro Twin;unfold CachedBlockTail.checkBlock.
 do 2(apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro]).
 apply(CachedRelRun.bind _ _ (CachedTwinBlockPass.Related a b)).
 - apply CachedTwinBlockPass.check;exact Twin.
 - intros x y Pass;apply CachedTwinBlockTail.check;assumption.
Qed.
End CachedTwinBlock.
Print Assumptions CachedTwinBlock.check.
