(** Arbitrarily interleaved source get/tryTake/set-done calls grant at
    most one successful claim of a record. The theorem expands each call
    into the typed take/duplicate/put reference protocol; uniqueness is
    derived at its actual release points. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceInstallRecordState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallClaimHistory.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(A:Type).
Local Abbreviation S:=(R.RecordState A).
Local Abbreviation State:=(P.State S bool).
Local Abbreviation Event:=(P.Event S bool).
Definition Allowed(f:S->bool*S):=f=R.take A.
Definition AllowedOp(op:H.Request S bool):=match op with
 |H.Get=>True|H.ModifyGet f=>Allowed f|H.Swap value=>exists q,value=R.Done A q end.
Definition SafePhase(p:P.Phase S bool):=match p with
 |P.WaitingModify f|P.HeldModify f _=>Allowed f
 |P.WaitingSwap value=>exists q,value=R.Done A q|_=>True end.
Definition Safe(s:State):=forall w,SafePhase(P.threads s w).
Definition AllowedEvent(event:Event):=match event with
 |P.Modify _ old answer next=>(answer,next)=R.take A old
 |P.Swapped _ old next=>exists q,next=R.Done A q
 |_=>True end.
Lemma replaced(s:State)w phase cell:Safe s->SafePhase phase->
 Safe(P.mkState cell(P.replace(P.threads s)w phase)).
Proof.
 intros Before Next j;cbn[P.threads];destruct(Nat.eq_dec j w)as[->|Different].
 - rewrite P.same;exact Next.
 - rewrite P.other by exact Different;apply Before.
Qed.
Lemma invoked s w op out:Safe s->AllowedOp op->H.invoke S bool w op s=Some out->Safe out.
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
 - assert(Value:exists q,next=R.Done A q)by(pose proof(Before w)as At;rewrite Thread in At;exact At).
   destruct(P.cell s)as[old|];inversion Run;subst out event;split;try exact I;try exact Before.
   + apply replaced;[exact Before|exact I].
   + exact Value.
Qed.
Inductive Step:State->Event->State->Prop:=
 |call:forall s w op out,AllowedOp op->H.invoke S bool w op s=Some out->Step s P.Silent out
 |advance:forall s w out event,P.tick w s=Some(out,event)->Step s event out.
Inductive Runs:State->list Event->State->Prop:=
 |refl:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem history s events out:Runs s events out->Safe s->
 H.Runs S bool s events out /\ Safe out /\ Forall AllowedEvent events.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before.
 - split;[constructor|split;[exact Before|constructor]].
 - assert(One:H.Step S bool s event mid /\ Safe mid /\ AllowedEvent event).
   {destruct First as[st w op next AllowedCall Inv|st w next ev Tick].
    - split;[eapply H.call;exact Inv|split;[eapply invoked;[exact Before|exact AllowedCall|exact Inv]|exact I]].
    - split;[eapply H.advance;exact Tick|eapply tick_safe;[exact Before|exact Tick]]. }
   destruct One as[FirstTrace[Mid EventOk]];destruct(IH Mid)as[RestTrace[Last All]].
   split;[eapply H.more;[exact FirstTrace|exact RestTrace]|split;[exact Last|constructor;assumption]].
Qed.
Definition claim(event:Event):nat:=match event with P.Modify _ _ true _=>1|_=>0 end.
Fixpoint claims(events:list Event):nat:=match events with []=>0|e::rest=>claim e+claims rest end.
Definition Budget(value:S)n:=n<=1 /\ (0<n->value<>R.Free A).
Lemma step_budget value event next n:P.Observe value event next->AllowedEvent event->Budget value n->
 Budget next(n+claim event).
Proof.
 destruct event as[|w read|w old answer new|w old new];cbn[P.Observe AllowedEvent claim];
 intros Seen AllowedCall Before.
 - subst next;rewrite Nat.add_0_r;exact Before.
 - destruct Seen as[Read Next];subst next;rewrite Nat.add_0_r;exact Before.
 - destruct Seen as[Old Next];subst old next.
   destruct value;cbn[R.take]in AllowedCall;inversion AllowedCall;subst answer new;
     unfold Budget in *;destruct Before as[Bound Nonfree];split;try lia;try discriminate.
     assert(n=0)by(destruct n;[reflexivity|exfalso;apply(Nonfree ltac:(lia));reflexivity]);lia.
 - destruct Seen as[Old Next];subst old next;destruct AllowedCall as[q Equal];subst new.
   unfold Budget in *;destruct Before as[Bound Nonfree];split;[lia|intros;discriminate].
Qed.
Theorem observed value events out:H.Observations S bool value events out->Forall AllowedEvent events->
 forall n,Budget value n->Budget out(n+claims events).
Proof.
 intro Trace;induction Trace as[v|v event mid events out Seen Rest IH];intros All n Before.
 - cbn[claims];rewrite Nat.add_0_r;exact Before.
 - inversion All as[|ev rest EventOk AllRest];subst;pose proof(step_budget v event mid n Seen EventOk Before)as Next.
   specialize(IH AllRest(n+claim event)Next);cbn[claims];replace(n+(claim event+claims events))with
    ((n+claim event)+claims events)by lia;exact IH.
Qed.
Theorem initialized events out:Runs(P.initial(R.Free A))events out->
 exists value,P.Good value out /\ Safe out /\ claims events<=1 /\ (0<claims events->value<>R.Free A).
Proof.
 intro Run;destruct(history _ _ _ Run ltac:(intro;exact I))as[Trace[SafeOut All]].
 destruct(H.initialized S bool(R.Free A)events out Trace)as[value[Seen Good]].
 pose proof(observed _ _ _ Seen All 0 ltac:(split;[lia|lia]))as Bound.
 exists value;split;[exact Good|split;[exact SafeOut|exact Bound]].
Qed.
End Payload.
End SourceInstallClaimHistory.
Print Assumptions SourceInstallClaimHistory.initialized.
