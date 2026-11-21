(** At most one actual set(done) release per record, including arbitrary
    overlap with get/tryTake calls. The bound follows from checked
    publication control, not from an assumed publication history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation
 SourceInstallClaimHistory SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationHistory.
Module S:=SourceInstallPublicationControl.
Module V:=SourceInstallPublicationPreservation.
Module C:=SourceInstallClaimHistory.
Module R:=SourceInstallRecordState.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Payload.
Context(A:Type).
Local Abbreviation Value:=(R.RecordState A).
Definition publication(event:P.Event Value bool):nat:=match event with P.Swapped _ _ _=>1|_=>0 end.
Fixpoint publications(events:list(P.Event Value bool)):=match events with []=>0|e::rest=>publication e+publications rest end.
Theorem step_projection s event out:S.Step A s event out->C.Step A(S.reference A s)event(S.reference A out).
Proof.
 intro Run;destruct Run as[s owner out Read|s owner out Take|s owner q out Write|s owner out event Tick].
 - unfold S.get in Read;destruct(H.invoke Value bool owner H.Get(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Read as Out;subst out;cbn[S.kept S.reference];eapply C.call with(op:=H.Get);[exact I|exact Call].
 - unfold S.take in Take;destruct(H.invoke Value bool owner(H.ModifyGet(R.take A))(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Take as Out;subst out;cbn[S.kept S.reference];eapply C.call with(op:=H.ModifyGet(R.take A));[reflexivity|exact Call].
 - unfold S.publish in Write;destruct(S.ticket A s);try discriminate;destruct(owner0=?owner);[|discriminate].
   destruct(H.invoke Value bool owner(H.Swap(R.Done A q))(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Write as Out;subst out;cbn[S.reference];eapply C.call with(op:=H.Swap(R.Done A q));[exists q;reflexivity|exact Call].
 - unfold S.advance in Tick;destruct(P.tick owner(S.reference A s))as[[raw ev]|]eqn:Call;[|discriminate].
   injection Tick as Out Event;subst out event;destruct ev as[|who read|who old answer next|who old next];try destruct answer;
   cbn[S.observed S.kept S.reference];eapply C.advance;exact Call.
Qed.
Theorem one s event out:S.Step A s event out->
 length(S.completed A out)=publication event+length(S.completed A s).
Proof.
 intro Run;destruct Run as[s owner out Read|s owner out Take|s owner q out Write|s owner out event Tick].
 - unfold S.get in Read;destruct(H.invoke Value bool owner H.Get(S.reference A s));[|discriminate].
   injection Read as Out;subst out;reflexivity.
 - unfold S.take in Take;destruct(H.invoke Value bool owner(H.ModifyGet(R.take A))(S.reference A s));[|discriminate].
   injection Take as Out;subst out;reflexivity.
 - unfold S.publish in Write;destruct(S.ticket A s);try discriminate;destruct(owner0=?owner);[|discriminate].
   destruct(H.invoke Value bool owner(H.Swap(R.Done A q))(S.reference A s));[|discriminate].
   injection Write as Out;subst out;reflexivity.
 - unfold S.advance in Tick;destruct(P.tick owner(S.reference A s))as[[raw ev]|];[|discriminate].
   injection Tick as Out Event;subst out event;destruct ev as[|who read|who old answer next|who old next];try destruct answer;reflexivity.
Qed.
Theorem preserved s events out:S.Runs A s events out->S.Valid A s->
 S.Valid A out /\ C.Runs A(S.reference A s)events(S.reference A out) /\
 length(S.completed A out)=publications events+length(S.completed A s).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before.
 - split;[exact Before|split;[constructor|reflexivity]].
 - destruct(IH(V.step A s event mid Before First))as[After[Trace Length]].
   split;[exact After|split].
   + eapply C.more;[apply step_projection;exact First|exact Trace].
   + pose proof(one s event mid First)as One;cbn[publications];lia.
Qed.
Theorem once events out:S.Runs A(S.initial A)events out->publications events<=1.
Proof.
 intro Run;destruct(preserved _ _ _ Run(S.initialized A))as[[value[Good[Safe[Nonfree[Aligned Ledger]]]]][Trace Length]].
 change(length(S.completed A out)=publications events+0)in Length;rewrite Nat.add_0_r in Length;rewrite<-Length.
 unfold S.Ledger in Ledger;destruct(S.ticket A out);try(rewrite Ledger;cbn;lia).
 destruct Ledger as[owner Equal];rewrite Equal;cbn;lia.
Qed.
End Payload.
End SourceInstallPublicationHistory.
Print Assumptions SourceInstallPublicationHistory.once.
