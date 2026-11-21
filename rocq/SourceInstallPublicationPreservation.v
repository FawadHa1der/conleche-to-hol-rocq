(** Publication control is preserved by actual, possibly overlapping,
    reads, tryTake calls and set(done) calls. A successful claim cannot
    recreate an installation permission after the record is nonfree. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceInstallPublicationControl SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefSwapShape SourceInstallRecordState SourceInstallClaimHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationPreservation.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module T:=SourceTypedRefSwapShape.
Module R:=SourceInstallRecordState.
Module C:=SourceInstallClaimHistory.
Section Payload.
Context(A:Type).
Local Abbreviation Value:=(R.RecordState A).
Theorem ordinary s owner op raw:S.Valid A s->T.NoSwap Value bool(H.waiting Value bool op)->
 C.AllowedOp A op->H.invoke Value bool owner op(S.reference A s)=Some raw->S.Valid A(S.kept A s raw).
Proof.
 intros[value[Good[Safe[Nonfree[Aligned Ledger]]]]]NoSwap Allowed Run.
 exists value;cbn[S.kept S.reference S.ticket S.completed];split.
 - eapply H.invoke_valid;[exact Good|exact Run].
 - split;[eapply C.invoked;[exact Safe|exact Allowed|exact Run]|split;[exact Nonfree|split;[|exact Ledger]]].
   intros who payload At;cbn[S.kept S.reference S.ticket]in At|-*;apply(Aligned who payload).
   eapply T.invoked;[exact NoSwap|exact Run|exact At].
Qed.
Theorem published s owner q out:S.Valid A s->S.publish A owner q s=Some out->S.Valid A out.
Proof.
 intros[value[Good[Safe[Nonfree[Aligned Ledger]]]]]Run;unfold S.publish in Run.
 destruct(S.ticket A s)as[|who|who|]eqn:Ticket;try discriminate.
 destruct(who=?owner)eqn:Same;[apply Nat.eqb_eq in Same;subst who|discriminate].
 destruct(H.invoke Value bool owner(H.Swap(R.Done A q))(S.reference A s))as[raw|]eqn:Call;[|discriminate].
 injection Run as Out;subst out;exists value;cbn[S.reference S.ticket S.completed];split.
 - eapply H.invoke_valid;[exact Good|exact Call].
 - split.
   + eapply C.invoked with(op:=H.Swap(R.Done A q));[exact Safe|exists q;reflexivity|exact Call].
   + split.
     * intro Different;apply Nonfree;discriminate.
     * split.
       -- intros other payload At;cbn[S.reference S.ticket]in At|-*.
          unfold H.invoke in Call;destruct(P.threads(S.reference A s)owner)as[| |f|v copied|f v|answer|v];try discriminate;
          injection Call as Raw;subst raw;cbn[P.update P.threads]in At;
          destruct(Nat.eq_dec other owner)as[->|Different];[reflexivity| |reflexivity|];
          rewrite P.other in At by exact Different;pose proof(Aligned other payload At)as Impossible;
          rewrite Ticket in Impossible;discriminate.
       -- unfold S.Ledger in Ledger|-*;cbn[S.ticket S.completed];rewrite Ticket in Ledger;exact Ledger.
Qed.
Lemma same_alignment s owner raw event:S.Aligned A s->P.tick owner(S.reference A s)=Some(raw,event)->
 S.Aligned A(S.kept A s raw).
Proof.
 intros Aligned Run who value At;cbn[S.kept S.reference S.ticket]in At|-*;apply(Aligned who value).
 exact(proj1(T.survivor Value bool(S.reference A s)owner raw event Run who value At)).
Qed.
Theorem advanced s owner raw event:S.Valid A s->P.tick owner(S.reference A s)=Some(raw,event)->
 S.Valid A(S.observed A s raw event).
Proof.
 intros[value[Good[Safe[Nonfree[Aligned Ledger]]]]]Run.
 destruct(P.refinement Value bool value(S.reference A s)owner raw event Good Run)as[next[Seen NextGood]].
 destruct(C.tick_safe A(S.reference A s)owner raw event Safe Run)as[NextSafe Allowed].
 destruct event as[|who read|who old answer new|who old new];cbn[P.Observe C.AllowedEvent]in Seen,Allowed.
 - subst next;exists value;split;[exact NextGood|split;[exact NextSafe|split;[exact Nonfree|split;[|exact Ledger]]]].
   eapply same_alignment;[exact Aligned|exact Run].
 - destruct Seen as[Read Next];subst next;exists value;split;[exact NextGood|split;[exact NextSafe|split;[exact Nonfree|split;[|exact Ledger]]]].
   eapply same_alignment;[exact Aligned|exact Run].
 - destruct Seen as[Old Next];subst old next;destruct answer.
   + assert(Old:value=R.Free A /\ new=R.Taken A).
     {destruct value;cbn[R.take]in Allowed;try discriminate;injection Allowed;intros;subst;split;reflexivity. }
     destruct Old as[Old New];subst value new.
     assert(Ticket:S.ticket A s=S.Unclaimed).
     {destruct(S.ticket A s)eqn:Ticket;[reflexivity| | |];exfalso;apply(Nonfree ltac:(discriminate));reflexivity. }
     exists(R.Taken A);cbn[S.observed S.reference S.ticket S.completed];split;[exact NextGood|split;[exact NextSafe|split]].
     * intros;discriminate.
     * split.
       -- intros other payload At;cbn[S.observed S.reference S.ticket]in At|-*.
          pose proof(proj1(T.survivor Value bool(S.reference A s)owner raw(P.Modify who(R.Free A)true(R.Taken A))Run other payload At))as Before.
          pose proof(Aligned other payload Before)as Impossible;rewrite Ticket in Impossible;discriminate.
       -- unfold S.Ledger in Ledger|-*;cbn[S.observed S.ticket S.completed];rewrite Ticket in Ledger;exact Ledger.
   + assert(Equal:new=value).
     {destruct value;cbn[R.take]in Allowed;try discriminate;injection Allowed;intros;subst;reflexivity. }
     subst new;exists value;split;[exact NextGood|split;[exact NextSafe|split;[exact Nonfree|split;[|exact Ledger]]]].
     eapply same_alignment;[exact Aligned|exact Run].
 - destruct Seen as[Old Next];subst old next;destruct Allowed as[q Equal];subst new.
   pose proof(T.swapped Value bool(S.reference A s)owner raw who value(R.Done A q)Run)as Pending.
   pose proof(Aligned who(R.Done A q)Pending)as Ticket.
   assert(Empty:S.completed A s=[]).
   {unfold S.Ledger in Ledger;rewrite Ticket in Ledger;exact Ledger. }
   exists(R.Done A q);cbn[S.observed S.reference S.ticket S.completed];split;[exact NextGood|split;[exact NextSafe|split]].
   + intros;discriminate.
   + split.
     * intros other payload At;cbn[S.observed S.reference S.ticket]in At|-*.
       destruct(T.survivor Value bool(S.reference A s)owner raw(P.Swapped who value(R.Done A q))Run other payload At)as[Before Different].
       pose proof(Aligned other payload Before)as Other;rewrite Ticket in Other;injection Other as Same;exfalso;apply Different;symmetry;exact Same.
     * unfold S.Ledger;cbn[S.observed S.ticket S.completed];exists who;rewrite Empty;reflexivity.
Qed.
Theorem step s event out:S.Valid A s->S.Step A s event out->S.Valid A out.
Proof.
 intros Before Run;destruct Run as[s owner out Read|s owner out Take|s owner q out Write|s owner out event Tick].
 - unfold S.get in Read;destruct(H.invoke Value bool owner H.Get(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Read as Out;subst out;eapply ordinary with(op:=H.Get);[exact Before|intros;discriminate|exact I|exact Call].
 - unfold S.take in Take;destruct(H.invoke Value bool owner(H.ModifyGet(R.take A))(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Take as Out;subst out;eapply ordinary with(op:=H.ModifyGet(R.take A));[exact Before|intros;discriminate|reflexivity|exact Call].
 - eapply published;eassumption.
 - unfold S.advance in Tick;destruct(P.tick owner(S.reference A s))as[[raw ev]|]eqn:Call;[|discriminate].
   injection Tick as Out Event;subst out event;eapply advanced;eassumption.
Qed.
End Payload.
End SourceInstallPublicationPreservation.
Print Assumptions SourceInstallPublicationPreservation.step.
