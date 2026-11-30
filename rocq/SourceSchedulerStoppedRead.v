(** A newly invoked stop get after the monotone true store returns true.
    Existing readers may first finish; no quiescent-reference assumption
    or substitution of a current value for an older retained reply is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol
 SourceTypedRefHistory SourceTypedRefTickRuns SourceTypedRefGetProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerStoppedRead.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module T:=SourceTypedRefTickRuns.
Module S:=SourceSchedulerStopReference.
Module SP:=SourceSchedulerStopProgress.
Theorem pending s who:P.Good true s->S.Safe s->P.threads s who=P.WaitingGet->exists events out,
 T.Runs bool unit s events out /\ length events<=5 /\ P.threads out who=P.Returned(inl true).
Proof.
 intros Good Safe Waiting;unfold P.Good in Good;destruct(P.cell s)as[stored|]eqn:Cell.
 - destruct Good as[Equal Rest];subst stored.
   destruct(SourceTypedRefGetProgress.occupied bool unit s who true Cell Waiting)as[events[out[Run[Bound Reply]]]].
   exists events,out;split;[exact Run|split;[lia|exact Reply]].
 - destruct Good as[owner[Own Others]];pose proof(Safe owner)as Allowed.
   destruct(P.threads s owner)as[| |f|held copied|f held|answer|next]eqn:At;cbn[P.owned S.SafePhase]in Own,Allowed;try discriminate;try contradiction.
   injection Own as Equal;subst held.
   assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
   destruct(T.reader bool unit s owner true copied At)as[prefix[mid[Read[ReadBound[Full[OldReply Frame]]]]]].
   assert(MidWaiting:P.threads mid who=P.WaitingGet)by(rewrite Frame by exact Different;exact Waiting).
   destruct(SourceTypedRefGetProgress.occupied bool unit mid who true Full MidWaiting)as[events[out[Run[Bound Reply]]]].
   exists(prefix++events),out;split;[eapply T.append;eassumption|split;[rewrite length_app;lia|exact Reply]].
Qed.
Theorem get s who:P.Good true s->S.Safe s->SP.Available who s->exists events out,
 S.Runs s events out /\ length events<=6 /\ P.threads out who=P.Returned(inl true) /\ P.Good true out /\ S.Safe out.
Proof.
 intros Good Safe Available;destruct(SP.invoke who s H.Get Available)as[mid[Call Waiting]].
 pose proof(H.invoke_valid bool unit true s who H.Get mid Good Call)as MidGood.
 pose proof(S.invoked s who H.Get mid Safe I Call)as MidSafe.
 destruct(pending mid who MidGood MidSafe Waiting)as[events[out[Ticks[Bound Reply]]]].
 assert(Run:S.Runs s(P.Silent::map snd events)out)by(eapply S.more;[eapply S.call with(op:=H.Get);[exact I|exact Call]|apply SP.ticks;exact Ticks]).
 destruct(S.after_stop s _ out Run Safe Good)as[After[AfterSafe Reads]].
 exists(P.Silent::map snd events),out;split;[exact Run|split;[cbn[length];rewrite length_map;lia|split;[exact Reply|split;assumption]]].
Qed.
End SourceSchedulerStoppedRead.
Print Assumptions SourceSchedulerStoppedRead.get.
