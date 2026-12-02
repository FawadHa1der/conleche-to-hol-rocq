(** Literal modifyGet control ends at its actual selected release tick.
    Stored values and returned replies are derived, not premises.
    A newly invoked modifyGet acquires the actual reference value,
    executes its callback and releases the result. Existing readers or
    modifiers may hold the cell; only their real release is advanced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceTypedRefAnyModifyProgress SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefModifyControl.
Section Values.
Context(V R:Type).
Definition Call who f s events out actual:=exists start held prefix,
 SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.ModifyGet f)s=Some start /\
 SourceTypedRefTickRuns.Runs V R start prefix held /\
 SourceTypedRefProtocol.threads held who=SourceTypedRefProtocol.HeldModify f actual /\
 SourceTypedRefProtocol.tick who held=Some(out,SourceTypedRefProtocol.Modify who actual(fst(f actual))(snd(f actual))) /\
 events=prefix++[(who,SourceTypedRefProtocol.Modify who actual(fst(f actual))(snd(f actual)))].
Theorem history who f s events out actual:Call who f s events out actual->
 SourceTypedRefHistory.Runs V R s(SourceTypedRefProtocol.Silent::map snd events)out.
Proof.
 intros(start & held & prefix & Invoke & Ticks & Held & Last & Events);subst events.
 eapply SourceTypedRefHistory.more;
 [eapply SourceTypedRefHistory.call;exact Invoke|apply SourceTypedRefGetCall.ticks].
 eapply SourceTypedRefTickRuns.append;[exact Ticks|].
 eapply SourceTypedRefTickRuns.more;[exact Last|constructor].
Qed.
Theorem returned who f s events out actual:Call who f s events out actual->
 SourceTypedRefProtocol.cell out=Some(snd(f actual)) /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f actual))).
Proof.
 intros(start & held & prefix & Invoke & Ticks & Held & Last & Events).
 unfold SourceTypedRefProtocol.tick in Last;rewrite Held in Last;injection Last as Out.
 subst out;split;[reflexivity|apply SourceTypedRefProtocol.same].
Qed.
Theorem complete who f s value:SourceTypedRefProtocol.Good value s->SourceTypedRefGetCall.Available V R who s->exists events out actual,
 Call who f s events out actual /\ length events<=4 /\
 SourceTypedRefGetCall.Available V R who out /\ SourceTypedRefProtocol.Good(snd(f actual))out.
Proof.
 intros Good Ready.
 set(start:=SourceTypedRefProtocol.update s who(SourceTypedRefProtocol.WaitingModify f)).
 assert(Invoke:SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.ModifyGet f)s=Some start).
 { unfold SourceTypedRefHistory.invoke;destruct Ready as[Idle|[answer Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 pose proof(SourceTypedRefHistory.invoke_valid V R value s who(SourceTypedRefHistory.ModifyGet f)start Good Invoke)as StartGood.
 assert(Waiting:SourceTypedRefProtocol.threads start who=SourceTypedRefProtocol.WaitingModify f).
 { unfold start,SourceTypedRefProtocol.update;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
 destruct(SourceTypedRefAnyModifyProgress.acquire V R start who f value StartGood Waiting)as(prefix & acquired & actual & Prefix & Bound & Full & Pending).
 set(held:=SourceTypedRefProtocol.mkState None(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads acquired)who(SourceTypedRefProtocol.HeldModify f actual))).
 set(out:=SourceTypedRefProtocol.mkState(Some(snd(f actual)))(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads held)who(SourceTypedRefProtocol.Returned(inr(fst(f actual)))))).
 assert(Take:SourceTypedRefProtocol.tick who acquired=Some(held,SourceTypedRefProtocol.Silent)).
 { unfold SourceTypedRefProtocol.tick;rewrite Pending,Full;reflexivity. }
 assert(Release:SourceTypedRefProtocol.tick who held=Some(out,SourceTypedRefProtocol.Modify who actual(fst(f actual))(snd(f actual)))).
 { unfold SourceTypedRefProtocol.tick,held;cbn[SourceTypedRefProtocol.threads];rewrite SourceTypedRefProtocol.same;reflexivity. }
 assert(Reply:SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f actual)))).
 { unfold out;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
 assert(Cell:SourceTypedRefProtocol.cell out=Some(snd(f actual)))by reflexivity.
 set(events:=prefix++[(who,SourceTypedRefProtocol.Silent);(who,SourceTypedRefProtocol.Modify who actual(fst(f actual))(snd(f actual)))]).
 assert(Executed:Call who f s events out actual).
 { exists start,held,(prefix++[(who,SourceTypedRefProtocol.Silent)]).
   split;[exact Invoke|split].
   - eapply SourceTypedRefTickRuns.append;[exact Prefix|eapply SourceTypedRefTickRuns.more;[exact Take|constructor]].
   - split;[unfold held;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same|split;[exact Release|]].
     unfold events;rewrite <-app_assoc;reflexivity. }
 destruct(SourceTypedRefHistory.trace V R value s _ out(history who f s events out actual Executed)Good)as(last & Observed & Last).
 assert(Equal:snd(f actual)=last)by(unfold SourceTypedRefProtocol.Good in Last;rewrite Cell in Last;exact(proj1 Last)).
 exists events,out,actual;split;[exact Executed|split;[unfold events;rewrite length_app;cbn[length];lia|split;[right;eexists;exact Reply|rewrite Equal;exact Last]]].
Qed.
End Values.
End SourceTypedRefModifyControl.
Print Assumptions SourceTypedRefModifyControl.complete.

Print Assumptions SourceTypedRefModifyControl.returned.
