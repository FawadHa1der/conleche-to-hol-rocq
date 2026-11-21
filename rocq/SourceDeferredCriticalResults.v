(** Completed source critical sections have exactly the computed batch
    insertion or minimum-removal result. The deterministic stage trace
    establishes the result independently of reader/mutex interleavings,
    which are stutters in this value-stage projection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCriticalStages SourceDeferredTreeBatch SourceDeferredTreeValues SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredCriticalResults.
Theorem terminal s answer:SourceDeferredCriticalStages.phase s=SourceDeferredCriticalStages.Finished answer->
 SourceDeferredCriticalStages.tick s=None.
Proof. intro Phase;unfold SourceDeferredCriticalStages.tick;rewrite Phase;reflexivity. Qed.
Theorem stopped s out answer:SourceDeferredCriticalStages.Runs s out->
 SourceDeferredCriticalStages.phase s=SourceDeferredCriticalStages.Finished answer->out=s.
Proof.
 intros Run Phase;destruct Run as[s|s mid out Tick Tail];[reflexivity|].
 rewrite(terminal s answer Phase)in Tick;discriminate.
Qed.
Theorem unique s first:SourceDeferredCriticalStages.Runs s first->forall second a b,
 SourceDeferredCriticalStages.phase first=SourceDeferredCriticalStages.Finished a->
 SourceDeferredCriticalStages.Runs s second->SourceDeferredCriticalStages.phase second=SourceDeferredCriticalStages.Finished b->first=second.
Proof.
 intro Run;induction Run as[s|s mid first Tick Tail IH];intros second a b First Other Second.
 - symmetry;eapply stopped;[exact Other|exact First].
 - inversion Other as[|start next last One Rest];subst.
   + rewrite(terminal second b Second)in Tick;discriminate.
   + rewrite Tick in One;injection One as Equal;subst next.
     eapply IH;[exact First|exact Rest|exact Second].
Qed.
Definition enqueue_result records tree:=SourceDeferredCriticalStages.mkState(SourceDeferredTreeBatch.run records tree)
 (SourceTreeCore.size tree+length records)(SourceDeferredCriticalStages.Finished None).
Definition pop_result tree:=let '(reply,next):=SourceDeferredTreeValues.pop tree in
 SourceDeferredCriticalStages.mkState next(match reply with None=>SourceTreeCore.size tree|Some _=>SourceTreeCore.size tree-1 end)
 (SourceDeferredCriticalStages.Finished reply).
Theorem enqueue_runs records tree:SourceDeferredCriticalStages.Runs(SourceDeferredCriticalStages.enqueue records tree)(enqueue_result records tree).
Proof.
 eapply SourceDeferredCriticalStages.more;[reflexivity|eapply SourceDeferredCriticalStages.more;[reflexivity|constructor]].
Qed.
Theorem pop_runs tree:SourceDeferredCriticalStages.Runs(SourceDeferredCriticalStages.pop tree)(pop_result tree).
Proof.
 unfold pop_result;destruct(SourceDeferredTreeValues.pop tree)as[reply next]eqn:Pop;destruct reply as[key|].
 - eapply SourceDeferredCriticalStages.more.
   + cbn[SourceDeferredCriticalStages.pop SourceDeferredCriticalStages.tick SourceDeferredCriticalStages.phase SourceDeferredCriticalStages.tree SourceDeferredCriticalStages.count];rewrite Pop;reflexivity.
   + eapply SourceDeferredCriticalStages.more;[reflexivity|constructor].
 - eapply SourceDeferredCriticalStages.more.
   + cbn[SourceDeferredCriticalStages.pop SourceDeferredCriticalStages.tick SourceDeferredCriticalStages.phase SourceDeferredCriticalStages.tree SourceDeferredCriticalStages.count];rewrite Pop;reflexivity.
   + constructor.
Qed.
Theorem enqueue_exact records tree out answer:
 SourceDeferredCriticalStages.Runs(SourceDeferredCriticalStages.enqueue records tree)out->
 SourceDeferredCriticalStages.phase out=SourceDeferredCriticalStages.Finished answer->out=enqueue_result records tree.
Proof.
 intros Run Phase;eapply unique;[exact Run|exact Phase|apply enqueue_runs|reflexivity].
Qed.
Theorem pop_exact tree out answer:SourceDeferredCriticalStages.Runs(SourceDeferredCriticalStages.pop tree)out->
 SourceDeferredCriticalStages.phase out=SourceDeferredCriticalStages.Finished answer->out=pop_result tree.
Proof.
 intros Run Phase;eapply unique with(b:=fst(SourceDeferredTreeValues.pop tree));[exact Run|exact Phase|apply pop_runs|].
 unfold pop_result;destruct(SourceDeferredTreeValues.pop tree);reflexivity.
Qed.
End SourceDeferredCriticalResults.
Print Assumptions SourceDeferredCriticalResults.enqueue_exact.
Print Assumptions SourceDeferredCriticalResults.pop_exact.
