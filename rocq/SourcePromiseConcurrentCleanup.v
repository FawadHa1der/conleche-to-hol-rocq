(** The source resolve-all loop performs real resolver calls. It may
    advance an existing mutex holder and does not require every worker
    resolver to be idle. Already published values remain readable and
    every visited promise is readable when its cleanup call returns. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseResolverProgress SourcePromiseSlots SourcePromiseReadHistory.
Unset Implicit Arguments.
Module SourcePromiseConcurrentCleanup.
Module P:=SourcePromiseProtocol.
Module R:=SourcePromiseResolverProgress.
Section Payload.
Context(A:Type)(empty:A)(who:nat).
Inductive Walk:list(P.State A)->list(P.State A)->Prop:=
 |done:Walk nil nil
 |more:forall state rest out tail,R.Call A who(Some empty)state out->Walk rest tail->Walk(state::rest)(out::tail).
Theorem complete states:Forall(P.Good A)states->Forall(R.Available A who)states->exists out,
 Walk states out /\ Forall(P.Good A)out /\ Forall(R.Available A who)out /\
 Forall(fun state=>exists value,SourcePromiseSlots.read A empty state=Some value)out /\
 Forall2(P.Runs A)states out.
Proof.
 intro Good;induction Good as[|state rest Valid Good IH];intro Ready;inversion Ready as[|head tail Available Rest];subst.
 - exists nil;repeat split;constructor.
 - destruct(R.complete A who(Some empty)state Valid Available)
   as[out[Call[History[After[Unlocked[OutReady[stored Stored]]]]]]].
   destruct(IH Rest)as[remaining[Calls[AllGood[AllReady[Readable Traces]]]]].
   exists(out::remaining);split;[constructor;assumption|split;[constructor;assumption|split;[constructor;assumption|split]]].
   + constructor;[unfold SourcePromiseSlots.read;rewrite Stored;destruct stored;eexists;reflexivity|exact Readable].
   + constructor;assumption.
Qed.
Theorem retains before after:Walk before after->Forall(P.Good A)before->
 forall index state value,nth_error before index=Some state->SourcePromiseSlots.read A empty state=Some value->
 exists out,nth_error after index=Some out /\ SourcePromiseSlots.read A empty out=Some value.
Proof.
 intro Calls;induction Calls as[|state rest out tail Call Calls IH];intros Good index selected value At Read;
 destruct index as[|index];cbn[nth_error]in At;try discriminate.
 - inversion Good as[|head remaining Valid GoodRest];subst.
   injection At as Equal;subst selected;exists out;split;[reflexivity|].
   destruct Call as[start[Invoke[Run Done]]].
   eapply SourcePromiseReadHistory.retained;[eapply P.call;[exact Invoke|exact Run]|exact Valid|exact Read].
 - inversion Good as[|head remaining Valid GoodRest];subst.
   destruct(IH GoodRest index selected value At Read)as[last[Last Kept]].
   exists last;split;assumption.
Qed.
End Payload.
End SourcePromiseConcurrentCleanup.
