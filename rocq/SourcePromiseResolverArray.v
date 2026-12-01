(** Indexed source promise resolution through the interleaving-capable
    protocol call. The occupied mutex is handled by actual protocol ticks;
    other pending resolvers do not require a quiescence assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseResolverProgress SourcePromiseArrayHistory SourcePromiseSlots ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseResolverArray.
Module P:=SourcePromiseProtocol.
Module R:=SourcePromiseResolverProgress.
Module H:=SourcePromiseArrayHistory.
Section Payload.
Context(A:Type).
Inductive Resolve who key value:list(P.State A)->list(P.State A)->Prop:=
 |missing:forall states,nth_error states key=None->Resolve who key value states states
 |resolved:forall states before after,nth_error states key=Some before->R.Call A who value before after->
 Resolve who key value states(ExportRoundsSet.set(P.State A)states key after).
Theorem history who key value states out:Resolve who key value states out->H.Runs A states out.
Proof.
 intro Actual;destruct Actual as[states Missing|states before after At[start[Invoke[Run Done]]]].
 - constructor.
 - eapply H.more;[eapply H.indexed;[exact At|eapply P.call;[exact Invoke|exact Run]]|constructor].
Qed.
Inductive Interleaved who key value:list(P.State A)->list(P.State A)->Prop:=
 |absent:forall states,nth_error states key=None->Interleaved who key value states states
 |called:forall states out before after,nth_error states key=Some before->nth_error out key=Some after->
 R.Call A who value before after->H.Runs A states out->Interleaved who key value states out.
Theorem interleaved_history who key value states out:Interleaved who key value states out->H.Runs A states out.
Proof. intro Actual;destruct Actual;[constructor|assumption]. Qed.
Theorem included who key value states out:Resolve who key value states out->Interleaved who key value states out.
Proof.
 intro Actual;pose proof(history who key value states out Actual)as History.
 destruct Actual as[states Missing|states before after At Call].
 - apply absent;exact Missing.
 - eapply called;[exact At|eapply H.same;exact At|exact Call|exact History].
Qed.
Theorem complete who key value states:H.Good A states->
 (forall state,nth_error states key=Some state->R.Available A who state)->
 exists out,Resolve who key value states out /\ H.Good A out /\ length out=length states.
Proof.
 intros Good Ready;destruct(nth_error states key)as[state|]eqn:At.
 - assert(Valid:P.Good A state)by(unfold H.Good in Good;rewrite Forall_forall in Good;apply Good;eapply nth_error_In;exact At).
   destruct(R.complete A who value state Valid(Ready state eq_refl))as[out[Call _]].
   assert(Actual:Resolve who key value states(ExportRoundsSet.set(P.State A)states key out))by(eapply resolved;[exact At|exact Call]).
   exists(ExportRoundsSet.set(P.State A)states key out);split;[exact Actual|].
   destruct(H.history A states _ (history who key value states _ Actual)Good)as[After[Size Reads]];split;assumption.
 - exists states;split;[apply missing;exact At|split;[exact Good|reflexivity]].
Qed.
End Payload.
End SourcePromiseResolverArray.
