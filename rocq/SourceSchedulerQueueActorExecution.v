(** Shared execution of the queue subsystem: one actor selects an actual
    source instruction, or one physical tree/count reference ticks. Every
    actor keeps its private program control; actual dependency/scheduler
    routing may interleave. Inactive-reference frames are
    consequences of these steps and are not inputs to this execution. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorCommands SourceSchedulerQueueActorCommandPreservation
 SourceSchedulerQueueActorTickFrames SourceSchedulerQueueActorRouting SourceSchedulerActorQuiet SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceSchedulerRawDeferredExecution SourceSchedulerDeferredCallerState SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution
 SourceDeferredRawFrames SourceTypedRefProtocol SourceTypedRefHistory SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Definition raw s:=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s).
Definition refresh s next:=SourceSchedulerQueueActorState.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerQueueActorState.shared V s)next)(SourceSchedulerQueueActorState.actors V s).
Lemma raw_caller who s:SourceSchedulerQueueActorTickFrames.raw V(SourceSchedulerQueueActorState.caller V who s)=raw s.
Proof. unfold SourceSchedulerQueueActorTickFrames.raw;rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity. Qed.
Lemma refreshed_caller who s next:SourceSchedulerQueueActorState.caller V who(refresh s next)=SourceSchedulerQueueActorTickFrames.target V(SourceSchedulerQueueActorState.caller V who s)next.
Proof.
 unfold SourceSchedulerQueueActorTickFrames.target,SourceSchedulerQueueActorState.rebase;rewrite SourceSchedulerQueueActorState.shared_caller.
 unfold SourceSchedulerQueueActorState.caller;rewrite SourceSchedulerQueueActorState.local_at;reflexivity.
Qed.
Theorem count_refresh hash base gate ds jobs s caller ref event next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref(raw s))=Some(ref,event)->SourceDeferredConcurrentRefs.observe_count(raw s)ref event=Some next->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(refresh s next) /\ SourceSchedulerQueueActorState.Quiet V(refresh s next).
Proof.
 intros Valid Quiet Tick Observe.
 assert(All:forall observer,SourceSchedulerDeferredCallerState.Valid V observer hash base gate ds jobs(SourceSchedulerQueueActorState.caller V observer(refresh s next)) /\ SourceSchedulerActorQuiet.Valid V observer(SourceSchedulerQueueActorState.caller V observer(refresh s next))).
 { intro observer;rewrite refreshed_caller;eapply SourceSchedulerQueueActorTickFrames.count;[exact(Valid observer)|exact(Quiet observer)|rewrite raw_caller;exact Tick|rewrite raw_caller;exact Observe]. }
 split;intro observer;[exact(proj1(All observer))|exact(proj2(All observer))].
Qed.
Theorem tree_refresh hash base gate ds jobs s caller ref event next:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(raw s))=Some(ref,event)->SourceDeferredConcurrentRefs.observe_tree(raw s)ref event=Some next->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(refresh s next) /\ SourceSchedulerQueueActorState.Quiet V(refresh s next).
Proof.
 intros Valid Quiet Tick Observe.
 assert(All:forall observer,SourceSchedulerDeferredCallerState.Valid V observer hash base gate ds jobs(SourceSchedulerQueueActorState.caller V observer(refresh s next)) /\ SourceSchedulerActorQuiet.Valid V observer(SourceSchedulerQueueActorState.caller V observer(refresh s next))).
 { intro observer;rewrite refreshed_caller;eapply SourceSchedulerQueueActorTickFrames.tree;[exact(Valid observer)|exact(Quiet observer)|rewrite raw_caller;exact Tick|rewrite raw_caller;exact Observe]. }
 split;intro observer;[exact(proj1(All observer))|exact(proj2(All observer))].
Qed.
Inductive Step hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |command:forall s who out,SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who s)out->
   Step hash base gate ds jobs s(SourceSchedulerQueueActorState.select V who s out)
 |count_tick:forall s caller ref event next,SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref(raw s))=Some(ref,event)->
   SourceDeferredConcurrentRefs.observe_count(raw s)ref event=Some next->Step hash base gate ds jobs s(refresh s next)
 |tree_tick:forall s caller ref event next,SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(raw s))=Some(ref,event)->
   SourceDeferredConcurrentRefs.observe_tree(raw s)ref event=Some next->Step hash base gate ds jobs s(refresh s next)
 |routing:forall s out,SourceSchedulerQueueActorRouting.Step V hash base gate ds jobs s out->Step hash base gate ds jobs s out.
Theorem one hash base gate ds jobs s out:Step hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intro Run;destruct Run as[s who out Actual|s caller ref event next Tick Observe|s caller ref event next Tick Observe|s out Actual];intros Valid Quiet.
 - exact(SourceSchedulerQueueActorCommandPreservation.both V who hash base gate ds jobs s out Actual Valid Quiet).
 - destruct(count_refresh hash base gate ds jobs s caller ref event next Valid Quiet Tick Observe)as[After Ready].
   split;[exact After|split;[exact Ready|]].
   eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.count_tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.count_observed;exact Observe]|constructor].
 - destruct(tree_refresh hash base gate ds jobs s caller ref event next Valid Quiet Tick Observe)as[After Ready].
   split;[exact After|split;[exact Ready|]].
   eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.tree_tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.tree_observed;exact Observe]|constructor].
 - destruct(SourceSchedulerQueueActorRouting.one V hash base gate ds jobs s out Actual Valid Quiet)as[After Ready].
   split;[exact After|split;[exact Ready|eapply SourceSchedulerRawDeferredExecution.more;[exact(SourceSchedulerQueueActorRouting.physical V hash base gate ds jobs s out Actual)|constructor]]].
Qed.
Inductive Runs hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Lemma append hash base gate ds jobs s mid out:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s mid->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs mid out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerRawDeferredExecution.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem history hash base gate ds jobs s out:Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Valid Quiet.
 - split;[exact Valid|split;[exact Quiet|constructor]].
 - destruct(one hash base gate ds jobs s mid First Valid Quiet)as[Mid[MidQuiet Prefix]].
   destruct(IH Mid MidQuiet)as[After[Ready Suffix]];split;[exact After|split;[exact Ready|eapply append;[exact Prefix|exact Suffix]]].
Qed.
Theorem initialized hash base gate ds jobs programs out:Runs hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)(SourceSchedulerQueueActorState.shared V out).
Proof. intro Run;exact(history hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out Run(SourceSchedulerQueueActorState.initialized V hash base gate ds jobs programs)(SourceSchedulerQueueActorState.initially_quiet V hash base gate ds jobs programs)). Qed.
Theorem count_available hash base gate ds jobs programs s who program op:
 Runs hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready program->exists ref,
 SourceTypedRefHistory.invoke nat unit who op(SourceDeferredConcurrentRefs.count_ref(raw s))=Some ref.
Proof.
 intros Run At;pose proof(proj1(proj2(initialized hash base gate ds jobs programs s Run))who)as Quiet.
 unfold SourceSchedulerQueueActorState.caller in Quiet;rewrite At in Quiet.
 exact(SourceSchedulerActorQuiet.count_available V who(SourceSchedulerQueueActorState.shared V s)program op Quiet).
Qed.
Theorem tree_available hash base gate ds jobs programs s who program op:
 Runs hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready program->exists ref,
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who op(SourceDeferredConcurrentRefs.tree_ref(raw s))=Some ref.
Proof.
 intros Run At;pose proof(proj1(proj2(initialized hash base gate ds jobs programs s Run))who)as Quiet.
 unfold SourceSchedulerQueueActorState.caller in Quiet;rewrite At in Quiet.
 exact(SourceSchedulerActorQuiet.tree_available V who(SourceSchedulerQueueActorState.shared V s)program op Quiet).
Qed.
End Payload.
End SourceSchedulerQueueActorExecution.
Print Assumptions SourceSchedulerQueueActorExecution.initialized.
Print Assumptions SourceSchedulerQueueActorExecution.count_available.
