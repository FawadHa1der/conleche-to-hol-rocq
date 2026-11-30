(** The computation discipline admits concrete complete get, tryTake and
    set(done) calls, including release of an already-held reference.
    These are actual invocation/tick paths; no atomic-call assumption or
    supplied completed-packet equality is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceInstallComputedControl SourceInstallPublicationControl
 SourceInstallPublicationTicks SourceInstallPublicationPreservation SourceInstallTakeProgress
 SourceInstallPublishProgress SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefTickRuns SourceTypedRefGetProgress SourceTypedRefAnyModifyProgress SourceTypedRefAnySwapProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallComputedCalls.
Module C:=SourceInstallComputedControl.
Module S:=SourceInstallPublicationControl.
Module L:=SourceInstallPublicationTicks.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type)(expected:V).
Theorem ticks before events raw:SourceTypedRefTickRuns.Runs(R.RecordState V)bool before events raw->
 forall s,S.reference V s=before->exists out,C.Runs V expected s(map snd events)out /\ S.reference V out=raw.
Proof.
 intro Run;induction Run as[before|before who event mid events raw Tick Rest IH];intros s Equal.
 - exists s;split;[apply C.done|exact Equal].
 - set(next:=S.observed V s mid event).
   destruct(IH next(L.reference_observed V s mid event))as[out[Run Final]].
   exists out;split;[|exact Final];cbn[map snd];eapply C.more;[|exact Run].
   apply C.tick with(owner:=who);unfold S.advance;rewrite Equal,Tick;reflexivity.
Qed.
Theorem get s who:S.Valid V s->SourceInstallTakeProgress.Available V who s->exists events out value,
 C.Runs V expected s events out /\ length events<=6 /\ S.Valid V out /\
 P.threads(S.reference V out)who=P.Returned(inl value).
Proof.
 intros Before Available;set(raw:=P.update(S.reference V s)who P.WaitingGet).
 assert(Invoke:H.invoke(R.RecordState V)bool who H.Get(S.reference V s)=Some raw).
 { unfold H.invoke;destruct Available as[Idle|[reply Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(mid:=S.kept V s raw).
 assert(Call:S.get V who s=Some mid)by(unfold S.get;rewrite Invoke;reflexivity).
 assert(First:C.Step V expected s P.Silent mid)by(eapply C.read;exact Call).
 pose proof(SourceInstallPublicationPreservation.step V s P.Silent mid Before(C.actual_step V expected _ _ _ First))as MidValid.
 assert(Waiting:P.threads(S.reference V mid)who=P.WaitingGet)by(unfold mid,S.kept,raw,P.update;cbn[S.reference P.threads];apply P.same).
 destruct MidValid as[current[Good Rest]].
 destruct(SourceTypedRefGetProgress.complete(R.RecordState V)bool(S.reference V mid)who current Good Waiting)
 as(events & rawOut & value & Ticks & Bound & Reply).
 destruct(ticks _ _ _ Ticks mid eq_refl)as[out[Run Reference]].
 assert(Whole:C.Runs V expected s(P.Silent::map snd events)out)by(eapply C.more;[exact First|exact Run]).
 exists(P.Silent::map snd events),out,value;split;[exact Whole|split;[cbn[length];rewrite length_map;lia|split]].
 - eapply L.valid;[exact(C.actual V expected _ _ _ Whole)|exact Before].
 - rewrite Reference;exact Reply.
Qed.
Theorem claim s who:S.Valid V s->SourceInstallTakeProgress.Available V who s->exists prefix out value,
 C.Runs V expected s(prefix++[P.Modify who value(fst(R.take V value))(snd(R.take V value))])out /\
 length prefix<=4 /\ S.Valid V out /\ P.threads(S.reference V out)who=P.Returned(inr(fst(R.take V value))) /\
 (if fst(R.take V value)then S.ticket V out=S.Held who else True).
Proof.
 intros Before Available;set(raw:=P.update(S.reference V s)who(P.WaitingModify(R.take V))).
 assert(Invoke:H.invoke(R.RecordState V)bool who(H.ModifyGet(R.take V))(S.reference V s)=Some raw).
 { unfold H.invoke;destruct Available as[Idle|[reply Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(mid:=S.kept V s raw).
 assert(Call:S.take V who s=Some mid)by(unfold S.take;rewrite Invoke;reflexivity).
 assert(First:C.Step V expected s P.Silent mid)by(eapply C.claim;exact Call).
 pose proof(SourceInstallPublicationPreservation.step V s P.Silent mid Before(C.actual_step V expected _ _ _ First))as MidValid.
 assert(Waiting:P.threads(S.reference V mid)who=P.WaitingModify(R.take V))by(unfold mid,S.kept,raw,P.update;cbn[S.reference P.threads];apply P.same).
 destruct MidValid as[current[Good Rest]].
 destruct(SourceTypedRefAnyModifyProgress.complete(R.RecordState V)bool(S.reference V mid)who(R.take V)current Good Waiting)
 as(prefix & rawOut & value & Ticks & Bound & Reply).
 destruct(ticks _ _ _ Ticks mid eq_refl)as[out[Run Reference]].
 rewrite map_app in Run;cbn[map snd]in Run.
 set(beforeLast:=P.Silent::(map snd prefix++[P.Silent])).
 assert(Whole:C.Runs V expected s(beforeLast++[P.Modify who value(fst(R.take V value))(snd(R.take V value))])out).
 { unfold beforeLast;cbn[app];rewrite<-app_assoc;cbn[app];eapply C.more;[exact First|exact Run]. }
 exists beforeLast,out,value;split;[exact Whole|split].
 - unfold beforeLast;cbn[length];rewrite length_app,length_map;cbn[length];lia.
 - split;[eapply L.valid;[exact(C.actual V expected _ _ _ Whole)|exact Before]|split;[rewrite Reference;exact Reply|]].
   destruct(fst(R.take V value))eqn:Answer;[|exact I].
   destruct(L.last V s beforeLast(P.Modify who value true(snd(R.take V value)))out(C.actual V expected _ _ _ Whole))as[last Step].
   eapply L.claimed;exact Step.
Qed.
Theorem publish s who:S.Valid V s->SourceInstallTakeProgress.Available V who s->S.ticket V s=S.Held who->exists prefix out old,
 C.Runs V expected s(prefix++[P.Swapped who old(R.Done V expected)])out /\ length prefix<=3 /\ S.Valid V out /\
 P.cell(S.reference V out)=Some(R.Done V expected) /\ P.threads(S.reference V out)who=P.Returned(inl old) /\ S.ticket V out=S.Spent.
Proof.
 intros Before Available Ticket;set(raw:=P.update(S.reference V s)who(P.WaitingSwap(R.Done V expected))).
 assert(Invoke:H.invoke(R.RecordState V)bool who(H.Swap(R.Done V expected))(S.reference V s)=Some raw).
 { unfold H.invoke;destruct Available as[Idle|[reply Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(mid:=S.mkState V raw(S.Publishing who)(S.completed V s)).
 assert(Call:S.publish V who expected s=Some mid)by(unfold S.publish;rewrite Ticket,Nat.eqb_refl,Invoke;reflexivity).
 assert(First:C.Step V expected s P.Silent mid)by(eapply C.publish;exact Call).
 pose proof(SourceInstallPublicationPreservation.step V s P.Silent mid Before(C.actual_step V expected _ _ _ First))as MidValid.
 assert(Waiting:P.threads(S.reference V mid)who=P.WaitingSwap(R.Done V expected))by(unfold mid,raw,P.update;cbn[S.reference P.threads];apply P.same).
 destruct MidValid as[current[Good Rest]].
 destruct(SourceTypedRefAnySwapProgress.complete(R.RecordState V)bool(S.reference V mid)who(R.Done V expected)current Good Waiting)
 as(prefix & rawOut & old & Ticks & Bound & Cell & Reply).
 destruct(ticks _ _ _ Ticks mid eq_refl)as[out[Run Reference]].
 rewrite map_app in Run;cbn[map snd]in Run.
 assert(Whole:C.Runs V expected s((P.Silent::map snd prefix)++[P.Swapped who old(R.Done V expected)])out)
 by(eapply C.more;[exact First|exact Run]).
 exists(P.Silent::map snd prefix),out,old;split;[exact Whole|split;[cbn[length];rewrite length_map;lia|split]].
 - eapply L.valid;[exact(C.actual V expected _ _ _ Whole)|exact Before].
 - split;[rewrite Reference;exact Cell|split;[rewrite Reference;exact Reply|]].
   destruct(L.last V s(P.Silent::map snd prefix)(P.Swapped who old(R.Done V expected))out(C.actual V expected _ _ _ Whole))as[last Last].
   eapply SourceInstallPublishProgress.spent;exact Last.
Qed.
End Payload.
End SourceInstallComputedCalls.
Print Assumptions SourceInstallComputedCalls.get.
Print Assumptions SourceInstallComputedCalls.claim.
Print Assumptions SourceInstallComputedCalls.publish.
