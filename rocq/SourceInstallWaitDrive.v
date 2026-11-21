(** Executable finite handshake scheduling over the concrete references.
    The scheduler uses actual get/swap replies; its control projection
    equals the certified sixteen-round mutex handshake. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SourceInstallWaitProtocol SourceInstallWaitSafety SourceInstallWaitRefs
 SourceInstallWaitRefinement SourceInstallWaitExecution SourceInstallRecordCalls SourceInstallRecordState SourceValueRefCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallWaitDrive.
Module P:=SourceInstallWaitProtocol.
Module H:=SourceInstallWaitSafety.
Module Q:=SourceInstallWaitRefs.
Module F:=SourceInstallWaitRefinement.
Module E:=SourceInstallWaitExecution.
Section Payload.
Context(A:Type)(payload:A)(commitOwner installOwner recordIndex:nat).
Definition advance side s:=match Q.tick A payload commitOwner installOwner recordIndex side s with Some out=>out|None=>s end.
Fixpoint drive fuel s:=match fuel with
 |0=>s|S fuel=>drive fuel(advance P.Installer(advance P.Commit s))end.
Lemma advance_projection side s:Q.Ready A payload recordIndex s->
 Q.Ready A payload recordIndex(advance side s) /\
 Q.control A(advance side s)=H.advance side(Q.control A s).
Proof.
 intro Ready;unfold advance,H.advance;destruct(P.tick side(Q.control A s))as[out|]eqn:Step.
 - destruct(F.complete A payload commitOwner installOwner recordIndex side s out Ready Step)
   as[next[Tick[Control Valid]]];rewrite Tick;split;assumption.
 - rewrite(F.local_definition A payload commitOwner installOwner recordIndex side s
    (F.blocked_local A side s Step)),Step;split;[exact Ready|reflexivity].
Qed.
Theorem projection fuel:forall s,Q.Ready A payload recordIndex s->
 Q.Ready A payload recordIndex(drive fuel s) /\ Q.control A(drive fuel s)=H.drive fuel(Q.control A s).
Proof.
 induction fuel as[|fuel IH];intros s Ready;[split;[exact Ready|reflexivity]|].
 destruct(advance_projection P.Commit s Ready)as[CommitReady CommitControl].
 destruct(advance_projection P.Installer(advance P.Commit s)CommitReady)as[InstallReady InstallControl].
 destruct(IH(advance P.Installer(advance P.Commit s))InstallReady)as[Last Projected].
 split;[exact Last|cbn[drive H.drive];rewrite Projected,InstallControl,CommitControl;reflexivity].
Qed.
Lemma joined s before mid after out:
 E.Runs A payload commitOwner installOwner recordIndex s before mid->
 E.Runs A payload commitOwner installOwner recordIndex mid after out->
 E.Runs A payload commitOwner installOwner recordIndex s(before++after)out.
Proof.
 intro First;induction First as[s|s side mid trace finish Step Rest IH];intro Last.
 - exact Last.
 - cbn[app];eapply E.more;[exact Step|apply IH;exact Last].
Qed.
Lemma advanced side s:exists trace,E.Runs A payload commitOwner installOwner recordIndex s trace(advance side s).
Proof.
 unfold advance;destruct(Q.tick A payload commitOwner installOwner recordIndex side s)as[out|]eqn:Step.
 - exists[side];eapply E.more;[exact Step|constructor].
 - exists[];constructor.
Qed.
Theorem runs fuel:forall s,exists trace,E.Runs A payload commitOwner installOwner recordIndex s trace(drive fuel s).
Proof.
 induction fuel as[|fuel IH];intro s;[exists[];constructor|].
 destruct(advanced P.Commit s)as[left Left].
 destruct(advanced P.Installer(advance P.Commit s))as[right Right].
 destruct(IH(advance P.Installer(advance P.Commit s)))as[rest Rest].
 exists(left++right++rest);eapply joined;[exact Left|eapply joined;[exact Right|exact Rest]].
Qed.
Local Opaque drive H.drive.
Theorem complete s:Q.Ready A payload recordIndex s->P.good(Q.control A s)=true->
 P.commit(Q.control A(drive 16 s))=P.Returned /\ P.installer(Q.control A(drive 16 s))=P.Finished /\
 SourceInstallRecordCalls.Ready A(SourceInstallRecordState.Done A payload)(Q.record A(drive 16 s)) /\
 SourceValueRefCalls.Ready nat 0(Q.waiting A(drive 16 s)).
Proof.
 intros Ready Good;destruct(projection 16 s Ready)as[FinalReady Projected].
 pose proof H.finite_completion as Checked;apply forallb_forall with(x:=Q.control A s)in Checked;[|apply P.states_complete].
 rewrite Good,<-Projected in Checked.
 destruct(runs 16 s)as[trace Run].
 remember(drive 16 s)as out eqn:Out in FinalReady,Checked,Run|-*.
 assert(Phases:P.commit(Q.control A out)=P.Returned /\ P.installer(Q.control A out)=P.Finished).
 {unfold H.complete in Checked;destruct(P.commit(Q.control A out)),(P.installer(Q.control A out));try discriminate;split;reflexivity. }
 destruct Phases as[Returned Finished];split;[exact Returned|split;[exact Finished|]].
 destruct(E.observe A payload commitOwner installOwner recordIndex s trace out Run Ready)as[History Last].
 pose proof(P.history(Q.control A s)trace(Q.control A out)History Good)as FinalGood.
 pose proof(H.returned_is_published(Q.control A out)FinalGood Returned)as Done.
 pose proof(H.returned_is_reset(Q.control A out)FinalGood Returned)as Reset.
 destruct FinalReady as[Record Waiting];split.
 - rewrite Done in Record;exact Record.
 - rewrite Reset in Waiting;exact Waiting.
Qed.
End Payload.
End SourceInstallWaitDrive.
Print Assumptions SourceInstallWaitDrive.complete.
