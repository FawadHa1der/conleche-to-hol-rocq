(** Reference availability follows the sequential caller program position.
    A frame records that another actor does not operate this actor's
    inactive reference. Whole-actor scheduling must establish that frame;
    it is not a property of unrestricted raw scheduler histories. *)
From ConLeche Require Import SourceSchedulerCallerQuiet SourceTypedRefQuiet
 SourceTypedRefProtocol SourceTypedRefHistory SourceTreeCore SourceDeferredRefCalls
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerDeferredCallerExecution SourceSchedulerRawDeferredState
 SourceDeferredConcurrentRefs SourceSchedulerTreeModifyCaller SourceSchedulerCountReadCaller
 SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller SourceDeferredCallerProgram
 SourceSchedulerCountInstructionComplete SourceDeferredStageCallbacks.
Unset Implicit Arguments.
Module SourceSchedulerActorQuiet.
Section Payload.
Context(V:Type)(who:nat).
Definition treePhase(s:SourceSchedulerDeferredCallerState.State V):=
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerDeferredCallerState.shared V s)))who.
Definition countPhase(s:SourceSchedulerDeferredCallerState.State V):=
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerDeferredCallerState.shared V s)))who.
Definition TreeReady s:=match s with
 |SourceSchedulerDeferredCallerState.Tree _ state=>SourceSchedulerCallerQuiet.Tree V who state
 |_=>SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase s)end.
Definition CountReady s:=match s with
 |SourceSchedulerDeferredCallerState.Reading _ state=>SourceSchedulerCallerQuiet.Read V who state
 |SourceSchedulerDeferredCallerState.Counting _ state=>SourceSchedulerCallerQuiet.Count V who state
 |_=>SourceTypedRefQuiet.Quiet nat unit(countPhase s)end.
Definition Valid s:=TreeReady s /\ CountReady s.
Definition OutsideTree(s:SourceSchedulerDeferredCallerState.State V):Prop:=match s with SourceSchedulerDeferredCallerState.Tree _ _=>False|_=>True end.
Definition OutsideCount(s:SourceSchedulerDeferredCallerState.State V):Prop:=match s with SourceSchedulerDeferredCallerState.Reading _ _|SourceSchedulerDeferredCallerState.Counting _ _=>False|_=>True end.
Definition Frame s out:=
 (OutsideTree s->treePhase out=treePhase s)/\
 (OutsideCount s->countPhase out=countPhase s).
Theorem one hash base gate ds jobs s out:
 SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->
 Frame s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run;intros[TF CF][T C];split;try assumption.
 - unfold CountReady,SourceSchedulerCallerQuiet.Read in C;rewrite H in C;exact C.
 - unfold TreeReady,SourceSchedulerCallerQuiet.Tree in T;rewrite H in T;exact T.
 - unfold CountReady,SourceSchedulerCallerQuiet.Count in C;rewrite H in C;exact C.
 - change(SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase(SourceSchedulerDeferredCallerState.Reading V out)));rewrite(TF I);exact T.
 - eapply SourceSchedulerCallerQuiet.read;[exact H|exact C].
 - eapply SourceSchedulerCallerQuiet.tree;[exact H|exact T].
 - change(SourceTypedRefQuiet.Quiet nat unit(countPhase(SourceSchedulerDeferredCallerState.Tree V out)));rewrite(CF I);exact C.
 - change(SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase(SourceSchedulerDeferredCallerState.Counting V out)));rewrite(TF I);exact T.
 - eapply SourceSchedulerCallerQuiet.count;[exact H|exact C].
 - change(SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase(SourceSchedulerDeferredCallerState.Locking V out)));rewrite(TF I);exact T.
 - change(SourceTypedRefQuiet.Quiet nat unit(countPhase(SourceSchedulerDeferredCallerState.Locking V out)));rewrite(CF I);exact C.
 - change(SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase(SourceSchedulerDeferredCallerState.Ready V out next)));rewrite(TF I);exact T.
 - change(SourceTypedRefQuiet.Quiet nat unit(countPhase(SourceSchedulerDeferredCallerState.Ready V out next)));rewrite(CF I);exact C.
 - change(SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next))));rewrite(TF I);exact T.
 - change(SourceTypedRefQuiet.Quiet nat unit(countPhase(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Insert records next))));rewrite(CF I);exact C.
 - change(SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(treePhase(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next))));rewrite(TF I);exact T.
 - change(SourceTypedRefQuiet.Quiet nat unit(countPhase(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Remove next))));rewrite(CF I);exact C.
Qed.
Theorem initialized hash base gate ds jobs program:
 Valid(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)program).
Proof. split;left;reflexivity. Qed.
Inductive Runs hash base gate ds jobs:SourceSchedulerDeferredCallerState.State V->SourceSchedulerDeferredCallerState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s next out,SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s next->Frame s next->Runs hash base gate ds jobs next out->Runs hash base gate ds jobs s out.
Theorem projection hash base gate ds jobs s out:Runs hash base gate ds jobs s out->SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs s out.
Proof. intro Run;induction Run;[constructor|econstructor;eassumption]. Qed.
Theorem history hash base gate ds jobs s out:Runs hash base gate ds jobs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem tree_available s program op:Valid(SourceSchedulerDeferredCallerState.Ready V s program)->
 exists raw,SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who op(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw.
Proof. intros[T C];apply SourceTypedRefQuiet.available;exact T. Qed.
Theorem count_available s program op:Valid(SourceSchedulerDeferredCallerState.Ready V s program)->
 exists raw,SourceTypedRefHistory.invoke nat unit who op(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw.
Proof. intros[T C];apply SourceTypedRefQuiet.available;exact C. Qed.
Theorem count_complete hash base gate ds jobs initial s op next:
 Runs hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)initial)
 (SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))->
 SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))
 (SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Run Permit.
 pose proof(history hash base gate ds jobs _ _ Run(initialized hash base gate ds jobs initial))as Quiet.
 destruct(count_available s(SourceSchedulerCountModifyCaller.program op next)(SourceTypedRefHistory.ModifyGet(SourceSchedulerCountModifyCaller.callback op))Quiet)as[raw Call].
 pose proof(proj1(SourceSchedulerDeferredCallerExecution.history V who hash base gate ds jobs _ _
 (projection hash base gate ds jobs _ _ Run)(SourceSchedulerDeferredCallerState.initialized V who hash base gate ds jobs initial)))as Shared.
 eapply SourceSchedulerCountInstructionComplete.complete;[exact Shared|exact Permit|exact Call].
Qed.
End Payload.
End SourceSchedulerActorQuiet.
Print Assumptions SourceSchedulerActorQuiet.history.
Print Assumptions SourceSchedulerActorQuiet.count_available.
Print Assumptions SourceSchedulerActorQuiet.count_complete.
