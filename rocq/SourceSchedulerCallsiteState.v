(** A per-record projection of scheduler call sites. Release indices move
    at invocation, while the reference phases remain independently
    interleaved. The cursor entitlement is linear in this projection;
    its connection to actual worker-local block consumption is separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerLabelledRef
 SourceSchedulerIssueLedger SourceSchedulerReleaseLedger SourceSchedulerReleaseTraversal.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCallsiteState.
Module P:=SourceTypedRefProtocol.
Module L:=SourceSchedulerLabelledRef.
Module I:=SourceSchedulerIssueLedger.
Module W:=SourceSchedulerReleaseLedger.
Module F:=SourceSchedulerReleaseTraversal.
Record State:=mkState{counter:L.State;frames:list F.Frame;ledger:list(nat*nat);cursor:bool}.
Definition initial rows count:=mkState(L.initial count)(W.initial rows)[]false.
Definition releaseResult s next parent key raw:=mkState raw next((parent,key)::ledger s)(cursor s).
Inductive Step(target:nat):State->option(P.Event nat nat)->State->Prop:=
 |release_target:forall s owner parent next raw,
   I.issue parent(frames s)=Some(next,target)->L.invoke owner(Some parent)(counter s)=Some raw->
   Step target s(Some P.Silent)(releaseResult s next parent target raw)
 |release_other:forall s parent next key,key<>target->I.issue parent(frames s)=Some(next,key)->
   Step target s None(releaseResult s next parent key(counter s))
 |cursor_call:forall s owner raw,cursor s=false->L.invoke owner(Some target)(counter s)=Some raw->
   Step target s(Some P.Silent)(mkState raw(frames s)(ledger s)true)
 |read_call:forall s owner raw,L.invoke owner None(counter s)=Some raw->
   Step target s(Some P.Silent)(mkState raw(frames s)(ledger s)(cursor s))
 |advance:forall s owner raw event,L.advance owner(counter s)=Some(raw,event)->
   Step target s(Some event)(mkState raw(frames s)(ledger s)(cursor s)).
Definition emit(event:option(P.Event nat nat))events:=match event with None=>events|Some e=>e::events end.
Inductive Runs target:State->list(P.Event nat nat)->State->Prop:=
 |done:forall s,Runs target s[]s
 |more:forall s event mid events out,Step target s event mid->Runs target mid events out->
   Runs target s(emit event events)out.
Theorem step_projection target s event out:Step target s event out->
 match event with None=>counter s=counter out|Some e=>L.Step(counter s)e(counter out)end.
Proof.
 intro Run;destruct Run;cbn[releaseResult counter];try reflexivity;
 eapply L.call||eapply L.tick;eassumption.
Qed.
Theorem projection target s events out:Runs target s events out->L.Runs(counter s)events(counter out).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];[constructor|].
 pose proof(step_projection target s event mid First)as One;destruct event;cbn[emit].
 - eapply L.more;[exact One|exact IH].
 - rewrite One;exact IH.
Qed.
Lemma issue_append frames ledger mid middle out last:I.Runs frames ledger mid middle->
 I.Runs mid middle out last->I.Runs frames ledger out last.
Proof.
 intro First;induction First;intro Rest;[exact Rest|eapply I.more;[exact H|apply IHFirst;exact Rest]].
Qed.
Theorem issue_step rows target s event out:I.Runs(W.initial rows)[](frames s)(ledger s)->
 Step target s event out->I.Runs(W.initial rows)[](frames out)(ledger out).
Proof.
 intros Before Run;destruct Run as[s owner parent next raw Issue Call|s parent next key Different Issue|
 s owner raw Cursor Call|s owner raw Call|s owner raw ev Tick];cbn[releaseResult frames ledger];try exact Before.
 - eapply issue_append;[exact Before|eapply I.more with(parent:=parent)(key:=target)(next:=next);[exact Issue|constructor]].
 - eapply issue_append;[exact Before|eapply I.more with(parent:=parent)(key:=key)(next:=next);[exact Issue|constructor]].
Qed.
Theorem issued_call s owner token raw:L.invoke owner token s=Some raw->
 L.issued raw=match token with Some label=>label::L.issued s|None=>L.issued s end.
Proof.
 unfold L.invoke;destruct(SourceTypedRefHistory.invoke nat nat owner(L.request token)(L.reference s));
 intro Run;[injection Run as Equal;subst raw;reflexivity|discriminate].
Qed.
Theorem issued_tick s owner raw event:L.advance owner s=Some(raw,event)->L.issued raw=L.issued s.
Proof.
 unfold L.advance;destruct(P.tick owner(L.reference s))as[[next ev]|];intro Run;[|discriminate].
 injection Run as Equal Event;subst raw event;destruct ev;reflexivity.
Qed.
End SourceSchedulerCallsiteState.
Print Assumptions SourceSchedulerCallsiteState.projection.
