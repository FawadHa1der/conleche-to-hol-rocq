(** A critical-stage trace cannot re-enter its pop instruction. If the
    current instruction is PopTree, the transaction is the original pop
    and its current tree is exactly its recorded starting tree. *)
From ConLeche Require Import SourceDeferredCriticalStages SourceDeferredTransactionView SourceDeferredTreeValues.
Unset Implicit Arguments.
Module SourceDeferredPopEntry.
Theorem tick_not_pop s out:SourceDeferredCriticalStages.tick s=Some out->SourceDeferredCriticalStages.phase out<>SourceDeferredCriticalStages.PopTree.
Proof.
 unfold SourceDeferredCriticalStages.tick;destruct(SourceDeferredCriticalStages.phase s)as[records|amount| |key|answer]eqn:Phase;try discriminate.
 - intro Run;injection Run as Out;subst out;discriminate.
 - intro Run;injection Run as Out;subst out;discriminate.
 - destruct(SourceDeferredTreeValues.pop(SourceDeferredCriticalStages.tree s))as[reply tree];intro Run;injection Run as Out;subst out;destruct reply;discriminate.
 - intro Run;injection Run as Out;subst out;discriminate.
Qed.
Theorem preserved s out:SourceDeferredCriticalStages.Runs s out->SourceDeferredCriticalStages.phase s<>SourceDeferredCriticalStages.PopTree->SourceDeferredCriticalStages.phase out<>SourceDeferredCriticalStages.PopTree.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply tick_not_pop;exact H]. Qed.
Theorem entry s out:SourceDeferredCriticalStages.Runs s out->SourceDeferredCriticalStages.phase out=SourceDeferredCriticalStages.PopTree->out=s.
Proof.
 intros Run Phase;destruct Run as[s|s mid out Tick Rest];[reflexivity|].
 exfalso;exact(preserved mid out Rest(tick_not_pop s mid Tick)Phase).
Qed.
Theorem transaction action tree out:SourceDeferredCriticalStages.Runs(SourceDeferredTransactionView.start action tree)out->SourceDeferredCriticalStages.phase out=SourceDeferredCriticalStages.PopTree->action=SourceDeferredTransactionView.Pop /\ out=SourceDeferredCriticalStages.pop tree.
Proof.
 intros Run Phase;pose proof(entry _ _ Run Phase)as Equal;rewrite Equal in Phase;destruct action;[discriminate Phase|split;[reflexivity|exact Equal]].
Qed.
End SourceDeferredPopEntry.
Print Assumptions SourceDeferredPopEntry.transaction.
