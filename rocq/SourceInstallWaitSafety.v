(** Publication cannot finish with the commit thread left asleep. A
    finite source-order schedule also completes both sides from every
    reachable handshake state; this is existence, not a fairness axiom. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SourceInstallWaitProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallWaitSafety.
Module P:=SourceInstallWaitProtocol.
Theorem no_lost_wakeup s:P.good s=true->P.installer s=P.Finished->P.commit s<>P.Sleeping.
Proof.
 intros Good Finished Sleeping;unfold P.good in Good;rewrite !andb_true_iff in Good.
 assert(Allowed:P.sleepAllowed s=true)by tauto.
 unfold P.sleepAllowed in Allowed;rewrite Finished,Sleeping in Allowed;discriminate.
Qed.
Theorem returned_is_published s:P.good s=true->P.commit s=P.Returned->P.done s=true.
Proof.
 intros Good Returned;unfold P.good in Good;rewrite !andb_true_iff in Good.
 assert(Value:P.returnedValue s=true)by tauto.
 unfold P.returnedValue in Value;rewrite Returned in Value;exact Value.
Qed.
Theorem returned_is_reset s:P.good s=true->P.commit s=P.Returned->P.announced s=false.
Proof.
 intros Good Returned;unfold P.good in Good;rewrite !andb_true_iff in Good.
 assert(Flag:Bool.eqb(P.announced s)(P.active(P.commit s))=true)by tauto.
 rewrite Returned in Flag;destruct(P.announced s);[discriminate|reflexivity].
Qed.
Definition advance side s:=match P.tick side s with Some out=>out|None=>s end.
Fixpoint drive fuel s:=match fuel with
 |0=>s|S fuel=>drive fuel(advance P.Installer(advance P.Commit s))end.
Definition complete s:=match P.commit s,P.installer s with P.Returned,P.Finished=>true|_,_=>false end.
Lemma finite_completion:forallb(fun s=>if P.good s then complete(drive 16 s)else true)P.states=true.
Proof. vm_compute;reflexivity. Qed.
Lemma joined s before mid after out:P.Runs s before mid->P.Runs mid after out->P.Runs s(before++after)out.
Proof.
 intro First;induction First as[s|s side mid trace end0 Step Rest IH];intro Last.
 - exact Last.
 - cbn[app];eapply P.more;[exact Step|apply IH;exact Last].
Qed.
Lemma advanced side s:exists trace,P.Runs s trace(advance side s).
Proof.
 unfold advance;destruct(P.tick side s)as[out|]eqn:Step.
 - exists[side];eapply P.more;[exact Step|constructor].
 - exists[];constructor.
Qed.
Lemma driven fuel:forall s,exists trace,P.Runs s trace(drive fuel s).
Proof.
 induction fuel as[|fuel IH];intro s;[exists[];constructor|].
 destruct(advanced P.Commit s)as[left Left].
 destruct(advanced P.Installer(advance P.Commit s))as[right Right].
 destruct(IH(advance P.Installer(advance P.Commit s)))as[rest Rest].
 exists(left++right++rest);eapply joined;[exact Left|eapply joined;[exact Right|exact Rest]].
Qed.
Local Opaque drive.
Theorem completes s:P.good s=true->exists trace out,P.Runs s trace out /\
 P.commit out=P.Returned /\ P.installer out=P.Finished /\ P.done out=true.
Proof.
 intro Good;pose proof finite_completion as Checked.
 apply forallb_forall with(x:=s)in Checked;[|apply P.states_complete];rewrite Good in Checked.
 destruct(driven 16 s)as[trace Run];remember(drive 16 s)as final eqn:Final in Checked,Run.
 exists trace,final;split;[exact Run|].
 assert(Phases:P.commit final=P.Returned /\ P.installer final=P.Finished).
 {unfold complete in Checked;destruct(P.commit final),(P.installer final);try discriminate;split;reflexivity. }
 destruct Phases as[Returned Finished];split;[exact Returned|split;[exact Finished|]].
 exact(returned_is_published final(P.history s trace final Run Good)Returned).
Qed.
Theorem initialized trace s:P.Runs P.initial trace s->
 (P.installer s=P.Finished->P.commit s<>P.Sleeping) /\
 exists continuation out,P.Runs s continuation out /\ P.commit out=P.Returned /\ P.installer out=P.Finished /\ P.done out=true.
Proof.
 intro Run;pose proof(P.initialized trace s Run)as Good;split.
 - apply no_lost_wakeup;exact Good.
 - apply completes;exact Good.
Qed.
End SourceInstallWaitSafety.
Print Assumptions SourceInstallWaitSafety.initialized.
