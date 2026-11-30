(** The actual stop get/set calls complete without global quiescence.
    A stopped writer may first finish the reader that holds its cell;
    pending readers and writers need not be absent. The final exchange
    stores true and the get continuation uses its retained read reply. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerStopReference SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefTickRuns SourceTypedRefThreadFrames SourceTypedRefGetProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerStopProgress.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module T:=SourceTypedRefTickRuns.
Module S:=SourceSchedulerStopReference.
Definition Available who(s:S.Ref):=P.threads s who=P.Idle \/ exists value,P.threads s who=P.Returned value.
Theorem invoke who s op:Available who s->exists out,H.invoke bool unit who op s=Some out /\ P.threads out who=H.waiting bool unit op.
Proof.
 intro Ready;exists(P.update s who(H.waiting bool unit op));split.
 - unfold H.invoke;destruct Ready as[Idle|[value Returned]];rewrite Idle||rewrite Returned;reflexivity.
 - unfold P.update;cbn[P.threads];apply P.same.
Qed.
Theorem ticks s events out:T.Runs bool unit s events out->S.Runs s(map snd events)out.
Proof. intro Run;induction Run as[s|s who event mid events out Tick Rest IH];[constructor|cbn[map snd];eapply S.more;[eapply S.advance;exact Tick|exact IH]]. Qed.
Theorem pending_get s who value:P.Good value s->S.Safe s->P.threads s who=P.WaitingGet->exists events out answer,
 S.Runs s events out /\ length events<=5 /\ P.threads out who=P.Returned(inl answer) /\ S.Safe out /\ exists last,P.Good last out.
Proof.
 intros Good Safe Waiting;destruct(SourceTypedRefGetProgress.complete bool unit s who value Good Waiting)as[events[out[answer[Actual[Bound Reply]]]]].
 pose proof(ticks s events out Actual)as Run;destruct(S.history s _ out Run Safe)as[History[After Allowed]].
 destruct(H.trace bool unit value s _ out History Good)as[last[Observed Last]].
 exists(map snd events),out,answer;split;[exact Run|split;[rewrite length_map;exact Bound|split;[exact Reply|split;[exact After|eexists;exact Last]]]].
Qed.
Theorem acquire_swap s who value:P.Good value s->S.Safe s->P.threads s who=P.WaitingSwap true->exists events out,
 T.Runs bool unit s events out /\ length events<=2 /\ P.cell out=Some value /\ P.threads out who=P.WaitingSwap true.
Proof.
 intros Good Safe Waiting;unfold P.Good in Good;destruct(P.cell s)as[stored|]eqn:Cell.
 - destruct Good as[Equal Empty];subst stored;exists[],s;split;[constructor|split;[cbn;lia|split;assumption]].
 - destruct Good as[owner[Own Others]];pose proof(Safe owner)as Allowed.
   destruct(P.threads s owner)as[| |f|held copied|f held|answer|next]eqn:At;cbn[P.owned S.SafePhase]in Own,Allowed;try discriminate;try contradiction.
   injection Own as Value;subst held.
   assert(Different:who<>owner)by(intro Equal;subst owner;rewrite Waiting in At;discriminate).
   destruct(T.reader bool unit s owner value copied At)as[events[out[Run[Bound[Full[Reply Frame]]]]]].
   exists events,out;split;[exact Run|split;[exact Bound|split;[exact Full|rewrite Frame by exact Different;exact Waiting]]].
Qed.
Theorem pending_stop s who value:P.Good value s->S.Safe s->P.threads s who=P.WaitingSwap true->exists prefix out,
 S.Runs s(prefix++[P.Swapped who value true])out /\ length prefix<=2 /\
 P.threads out who=P.Returned(inl value) /\ P.Good true out /\ S.Safe out.
Proof.
 intros Good Safe Waiting;destruct(acquire_swap s who value Good Safe Waiting)as[events[mid[Prefix[Bound[Full Pending]]]]].
 set(out:=P.mkState(Some true)(P.replace(P.threads mid)who(P.Returned(inl value)))).
 assert(Last:P.tick who mid=Some(out,P.Swapped who value true))by(unfold P.tick;rewrite Pending,Full;reflexivity).
 assert(Actual:T.Runs bool unit s(events++[(who,P.Swapped who value true)])out).
 { eapply T.append;[exact Prefix|eapply T.more;[exact Last|constructor]]. }
 pose proof(ticks s _ out Actual)as Run;rewrite map_app in Run;cbn[map snd]in Run.
 destruct(S.history s _ out Run Safe)as[History[After Allowed]].
 destruct(H.trace bool unit value s _ out History Good)as[last[Observed LastGood]].
 assert(LastValue:last=true).
 { unfold P.Good in LastGood;cbn[out P.cell]in LastGood;symmetry;exact(proj1 LastGood). }
 subst last;exists(map snd events),out;split;[exact Run|split;[rewrite length_map;exact Bound|split]].
 - unfold out;cbn[P.threads];apply P.same.
 - split;assumption.
Qed.
Theorem get s who value:P.Good value s->S.Safe s->Available who s->exists events out answer,
 S.Runs s events out /\ length events<=6 /\ P.threads out who=P.Returned(inl answer) /\ S.Safe out /\ exists last,P.Good last out.
Proof.
 intros Good Safe Ready;destruct(invoke who s H.Get Ready)as[mid[Call Waiting]].
 pose proof(H.invoke_valid bool unit value s who H.Get mid Good Call)as MidGood.
 pose proof(S.invoked s who H.Get mid Safe I Call)as MidSafe.
 destruct(pending_get mid who value MidGood MidSafe Waiting)as[events[out[answer[Run[Bound Rest]]]]].
 exists(P.Silent::events),out,answer;split;[eapply S.more;[eapply S.call with(op:=H.Get);[exact I|exact Call]|exact Run]|split;[cbn;lia|exact Rest]].
Qed.
Theorem stop s who value:P.Good value s->S.Safe s->Available who s->exists prefix out,
 S.Runs s(prefix++[P.Swapped who value true])out /\ length prefix<=3 /\
 P.threads out who=P.Returned(inl value) /\ P.Good true out /\ S.Safe out.
Proof.
 intros Good Safe Ready;destruct(invoke who s(H.Swap true)Ready)as[mid[Call Waiting]].
 pose proof(H.invoke_valid bool unit value s who(H.Swap true)mid Good Call)as MidGood.
 pose proof(S.invoked s who(H.Swap true)mid Safe eq_refl Call)as MidSafe.
 destruct(pending_stop mid who value MidGood MidSafe Waiting)as[prefix[out[Run[Bound Rest]]]].
 exists(P.Silent::prefix),out;split;[cbn; eapply S.more;[eapply S.call with(op:=H.Swap true);[exact eq_refl|exact Call]|exact Run]|split;[cbn;lia|exact Rest]].
Qed.
End SourceSchedulerStopProgress.
Print Assumptions SourceSchedulerStopProgress.get.
Print Assumptions SourceSchedulerStopProgress.stop.
