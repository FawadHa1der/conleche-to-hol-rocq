(** stopWorkers' resolveAll walk executes each actual resolve call with
    an empty slot. Already resolved/cancelled values remain unchanged;
    every formerly unresolved promise becomes readable. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseAtomic SourcePromiseReady SourcePromiseSlots.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCleanup.
Module P:=SourcePromiseProtocol.
Module C:=SourcePromiseAtomic.
Module R:=SourcePromiseReady.
Module S:=SourcePromiseSlots.
Section Payload.
Context(A:Type)(empty:A)(owner:nat).
Fixpoint resolve(states:list(P.State A)):option(list(P.State A)):=match states with
 |[]=>Some[]|state::rest=>match C.run A owner(Some empty)state with
   |None=>None|Some out=>match resolve rest with None=>None|Some tail=>Some(out::tail)end end end.
Definition Resolved before after:=R.Ready A after /\
 P.stored A after=C.first A(P.stored A before)(Some empty).
Theorem complete states:Forall(R.Ready A)states->exists out,
 resolve states=Some out /\ Forall2 Resolved states out.
Proof.
 intro All;induction All as[|state rest Ready All IH].
 - exists[];split;[reflexivity|constructor].
 - destruct(R.complete A owner(Some empty)state Ready)as[next[Run[Valid Stored]]].
   destruct IH as[tail[Rest Related]];exists(next::tail);split.
   + cbn[resolve];rewrite Run,Rest;reflexivity.
   + constructor;[split;assumption|exact Related].
Qed.
Theorem readable before after:Resolved before after->exists value,S.read A empty after=Some value.
Proof.
 intros[Ready Stored];unfold S.read;rewrite Stored;unfold C.first.
 destruct(P.stored A before)as[[value|]|];eexists;reflexivity.
Qed.
Theorem retains before after value:Resolved before after->S.read A empty before=Some value->
 S.read A empty after=Some value.
Proof.
 intros[Ready Stored]Read;unfold S.read in *;rewrite Stored;unfold C.first.
 destruct(P.stored A before);[exact Read|discriminate].
Qed.
Theorem all_readable before after:Forall2 Resolved before after->
 Forall(fun state=>exists value,S.read A empty state=Some value)after.
Proof. intro Related;induction Related;constructor;[eapply readable;exact H|exact IHRelated]. Qed.
Theorem all_ready before after:Forall2 Resolved before after->Forall(R.Ready A)after.
Proof. intro Related;induction Related;constructor;[exact(proj1 H)|exact IHRelated]. Qed.
Theorem completes states:Forall(R.Ready A)states->exists out,resolve states=Some out /\
 Forall(R.Ready A)out /\ Forall(fun state=>exists value,S.read A empty state=Some value)out /\
 Forall2 Resolved states out.
Proof.
 intro Ready;destruct(complete states Ready)as[out[Run Related]];exists out;split;[exact Run|].
 split;[exact(all_ready states out Related)|split;[exact(all_readable states out Related)|exact Related]].
Qed.
End Payload.
End SourcePromiseCleanup.
Print Assumptions SourcePromiseCleanup.completes.
Print Assumptions SourcePromiseCleanup.retains.
