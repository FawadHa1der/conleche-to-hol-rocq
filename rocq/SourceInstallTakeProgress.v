(** Complete tryTake with actual contention and publication permission.
    Its answer comes from the state acquired by modifyGet, and a true
    reply produces the exact caller's unique publication ticket. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation
 SourceInstallPublicationTicks SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAnyModifyProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallTakeProgress.
Module S:=SourceInstallPublicationControl.
Module L:=SourceInstallPublicationTicks.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(A:Type).
Definition Available who s:=P.threads(S.reference A s)who=P.Idle \/ exists answer,P.threads(S.reference A s)who=P.Returned answer.
Theorem complete s who:S.Valid A s->Available who s->exists prefix out actual,
 S.Runs A s(prefix++[P.Modify who actual(fst(R.take A actual))(snd(R.take A actual))])out /\
 length prefix<=4 /\ S.Valid A out /\ P.threads(S.reference A out)who=P.Returned(inr(fst(R.take A actual))) /\
 (if fst(R.take A actual)then S.ticket A out=S.Held who else True).
Proof.
 intros Before AvailableCall.
 set(raw:=P.update(S.reference A s)who(P.WaitingModify(R.take A))).
 assert(Invoke:H.invoke(R.RecordState A)bool who(H.ModifyGet(R.take A))(S.reference A s)=Some raw).
 { unfold H.invoke;destruct AvailableCall as[Idle|[answer Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(mid:=S.kept A s raw).
 assert(Call:S.take A who s=Some mid)by(unfold S.take;rewrite Invoke;reflexivity).
 assert(First:S.Step A s P.Silent mid)by(eapply S.claim;exact Call).
 pose proof(SourceInstallPublicationPreservation.step A s P.Silent mid Before First)as MidValid.
 assert(Waiting:P.threads(S.reference A mid)who=P.WaitingModify(R.take A))by(unfold mid,S.kept,raw,P.update;cbn[S.reference P.threads];apply P.same).
 destruct MidValid as[value[Good Rest]].
 destruct(SourceTypedRefAnyModifyProgress.complete(R.RecordState A)bool(S.reference A mid)who(R.take A)value Good Waiting)
 as[prefix[rawOut[actual[Ticks[Bound Reply]]]]].
 destruct(L.lift A _ _ _ Ticks mid eq_refl)as[out[Run Reference]].
 rewrite map_app in Run;cbn[map snd]in Run.
 set(beforeLast:=P.Silent::(map snd prefix++[P.Silent])).
 assert(Whole:S.Runs A s(beforeLast++[P.Modify who actual(fst(R.take A actual))(snd(R.take A actual))])out).
 { unfold beforeLast;cbn[app];rewrite<-app_assoc;cbn[app];eapply S.more;[exact First|exact Run]. }
 exists beforeLast,out,actual;split;[exact Whole|split].
 - unfold beforeLast;cbn[length];rewrite length_app,length_map;cbn[length];lia.
 - split;[eapply L.valid;[exact Whole|exact Before]|split;[rewrite Reference;exact Reply|]].
   destruct(fst(R.take A actual))eqn:Answer;[|exact I].
   destruct(L.last A s beforeLast(P.Modify who actual true(snd(R.take A actual)))out Whole)as[last Step].
   eapply L.claimed;exact Step.
Qed.
End Payload.
End SourceInstallTakeProgress.
Print Assumptions SourceInstallTakeProgress.complete.
