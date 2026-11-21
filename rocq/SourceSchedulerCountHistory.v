(** Arbitrarily interleaved scheduler decrement/get calls refine the
    typed reference protocol. Each actual modify release subtracts one,
    including saturation at zero; uniqueness of the scheduler tokens is
    a separate graph/cursor invariant, not assumed by this theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCountHistory.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceSchedulerCountCalls.
Local Abbreviation S:=nat.
Local Abbreviation State:=(P.State S nat).
Local Abbreviation Event:=(P.Event S nat).
Definition Allowed(f:S->nat*S):=f=C.decrement.
Definition AllowedOp(op:H.Request S nat):=match op with
 |H.Get=>True|H.ModifyGet f=>Allowed f|H.Swap value=>False end.
Definition SafePhase(p:P.Phase S nat):=match p with
 |P.WaitingModify f|P.HeldModify f _=>Allowed f
 |P.WaitingSwap value=>False|_=>True end.
Definition Safe(s:State):=forall w,SafePhase(P.threads s w).
Definition AllowedEvent(event:Event):=match event with
 |P.Modify _ old answer next=>(answer,next)=C.decrement old
 |P.Swapped _ old next=>False
 |_=>True end.
Lemma replaced(s:State)w phase cell:Safe s->SafePhase phase->
 Safe(P.mkState cell(P.replace(P.threads s)w phase)).
Proof.
 intros Before Next j;cbn[P.threads];destruct(Nat.eq_dec j w)as[->|Different].
 - rewrite P.same;exact Next.
 - rewrite P.other by exact Different;apply Before.
Qed.
Lemma invoked s w op out:Safe s->AllowedOp op->H.invoke S nat w op s=Some out->Safe out.
Proof.
 intros Before AllowedCall Run;unfold H.invoke in Run;destruct(P.threads s w)eqn:Thread;try discriminate;
 inversion Run;subst out;apply replaced;[exact Before|destruct op;exact AllowedCall|exact Before|destruct op;exact AllowedCall].
Qed.
Lemma tick_safe s w out event:Safe s->P.tick w s=Some(out,event)->Safe out /\ AllowedEvent event.
Proof.
 intros Before Run;unfold P.tick in Run;destruct(P.threads s w)as[| |f|v duplicated|f v|answer|next]eqn:Thread;try discriminate.
 - destruct(P.cell s)as[v|];inversion Run;subst out event;split;try exact I;try exact Before.
   apply replaced;[exact Before|exact I].
 - assert(Call:Allowed f)by(pose proof(Before w)as At;rewrite Thread in At;exact At).
   destruct(P.cell s)as[v|];inversion Run;subst out event;split;try exact I;try exact Before.
   apply replaced;[exact Before|exact Call].
 - destruct duplicated;inversion Run;subst out event;split;try exact I;
   apply replaced;[exact Before|exact I|exact Before|exact I].
 - assert(Call:Allowed f)by(pose proof(Before w)as At;rewrite Thread in At;exact At).
   inversion Run;subst out event;split;[apply replaced;[exact Before|exact I]|].
   unfold Allowed in Call;subst f;cbn[AllowedEvent];symmetry;apply surjective_pairing.
 - assert(Impossible:False)by(pose proof(Before w)as At;rewrite Thread in At;exact At);contradiction.
Qed.
Inductive Step:State->Event->State->Prop:=
 |call:forall s w op out,AllowedOp op->H.invoke S nat w op s=Some out->Step s P.Silent out
 |advance:forall s w out event,P.tick w s=Some(out,event)->Step s event out.
Inductive Runs:State->list Event->State->Prop:=
 |refl:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem history s events out:Runs s events out->Safe s->
 H.Runs S nat s events out /\ Safe out /\ Forall AllowedEvent events.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before.
 - split;[constructor|split;[exact Before|constructor]].
 - assert(One:H.Step S nat s event mid /\ Safe mid /\ AllowedEvent event).
   {destruct First as[st w op next AllowedCall Inv|st w next ev Tick].
    - split;[eapply H.call;exact Inv|split;[eapply invoked;[exact Before|exact AllowedCall|exact Inv]|exact I]].
    - split;[eapply H.advance;exact Tick|eapply tick_safe;[exact Before|exact Tick]]. }
   destruct One as[FirstTrace[Mid EventOk]];destruct(IH Mid)as[RestTrace[Last All]].
   split;[eapply H.more;[exact FirstTrace|exact RestTrace]|split;[exact Last|constructor;assumption]].
Qed.
Definition decrement(event:Event):nat:=match event with P.Modify _ _ _ _=>1|_=>0 end.
Fixpoint decrements(events:list Event):nat:=match events with []=>0|event::rest=>decrement event+decrements rest end.
Theorem observed value events out:H.Observations S nat value events out->Forall AllowedEvent events->
 out=value-decrements events.
Proof.
 intro Trace;induction Trace as[v|v event mid events out Seen Rest IH];intro All.
 - cbn[decrements];lia.
 - inversion All as[|ev tail EventOk AllRest];subst ev tail.
   rewrite(IH AllRest);cbn[decrements];destruct event as[|w read|w old answer next|w old next];
    cbn[P.Observe AllowedEvent decrement]in Seen,EventOk|-*.
   + subst mid;lia.
   + destruct Seen as[Read Next];subst mid;lia.
   + destruct Seen as[Old Next];subst old mid;unfold C.decrement in EventOk;injection EventOk as Reply Value;subst answer next;lia.
   + contradiction.
Qed.
Theorem initialized initial events out:Runs(P.initial initial)events out->
 P.Good(initial-decrements events)out /\ Safe out.
Proof.
 intro Run;destruct(history _ _ _ Run ltac:(intro;exact I))as[Trace[SafeOut All]].
 destruct(H.initialized S nat initial events out Trace)as[value[Seen Good]].
 rewrite(observed initial events value Seen All)in Good;split;assumption.
Qed.
End SourceSchedulerCountHistory.
Print Assumptions SourceSchedulerCountHistory.initialized.
