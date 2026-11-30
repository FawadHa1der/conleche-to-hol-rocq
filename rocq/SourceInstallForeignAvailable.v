(** Other callers' real record calls, and every actual reference tick,
    preserve an idle/returned observer. This is the record-availability
    invariant needed while that observer executes nextReady. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationTicks SourceInstallTakeProgress
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallForeignAvailable.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module F:=SourceTypedRefThreadFrames.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type).
Definition Available observer(raw:P.State(R.RecordState V)bool):=P.threads raw observer=P.Idle \/ exists reply,P.threads raw observer=P.Returned reply.
Theorem invoked observer owner op raw out:observer<>owner->H.invoke(R.RecordState V)bool owner op raw=Some out->Available observer raw->Available observer out.
Proof. intros Different Call Before;unfold Available in *;rewrite(F.invoke_other(R.RecordState V)bool raw owner op out Call observer Different);exact Before. Qed.
Theorem ticked observer owner raw out event:P.tick owner raw=Some(out,event)->Available observer raw->Available observer out.
Proof.
 intros Tick Before;destruct(Nat.eq_dec observer owner)as[Equal|Different].
 - subst observer;destruct Before as[Idle|[reply Returned]];unfold P.tick in Tick;rewrite Idle in Tick||rewrite Returned in Tick;discriminate.
 - unfold Available in *;rewrite(F.tick_other(R.RecordState V)bool raw owner out event Tick observer Different);exact Before.
Qed.
Inductive Step(observer:nat):S.State V->P.Event(R.RecordState V)bool->S.State V->Prop:=
 |read:forall s owner out,observer<>owner->S.get V owner s=Some out->Step observer s P.Silent out
 |claim:forall s owner out,observer<>owner->S.take V owner s=Some out->Step observer s P.Silent out
 |write:forall s owner value out,observer<>owner->S.publish V owner value s=Some out->Step observer s P.Silent out
 |tick:forall s owner event out,S.advance V owner s=Some(out,event)->Step observer s event out.
Theorem actual observer s event out:Step observer s event out->S.Step V s event out.
Proof. intro Run;destruct Run;[eapply S.read|eapply S.claim|eapply S.write|eapply S.tick];eassumption. Qed.
Theorem available observer s event out:Step observer s event out->SourceInstallTakeProgress.Available V observer s->SourceInstallTakeProgress.Available V observer out.
Proof.
 intros Run Before;change(Available observer(S.reference V s))in Before;change(Available observer(S.reference V out)).
 destruct Run as[s owner out Different Call|s owner out Different Call|s owner value out Different Call|s owner event out Call].
 - unfold S.get in Call;destruct(H.invoke(R.RecordState V)bool owner H.Get(S.reference V s))as[raw|]eqn:Invoke;try discriminate.
   injection Call as Equal;subst out;eapply invoked;eassumption.
 - unfold S.take in Call;destruct(H.invoke(R.RecordState V)bool owner(H.ModifyGet(R.take V))(S.reference V s))as[raw|]eqn:Invoke;try discriminate.
   injection Call as Equal;subst out;eapply invoked;eassumption.
 - unfold S.publish in Call;destruct(S.ticket V s)as[|holder|holder|];try discriminate;destruct(holder=?owner);try discriminate.
   destruct(H.invoke(R.RecordState V)bool owner(H.Swap(R.Done V value))(S.reference V s))as[raw|]eqn:Invoke;try discriminate.
   injection Call as Equal;subst out;eapply invoked;eassumption.
 - unfold S.advance in Call;destruct(P.tick owner(S.reference V s))as[[raw ev]|]eqn:Tick;try discriminate.
   injection Call as Equal Event;subst out event;rewrite SourceInstallPublicationTicks.reference_observed;eapply ticked;eassumption.
Qed.
End Payload.
End SourceInstallForeignAvailable.
Print Assumptions SourceInstallForeignAvailable.available.
