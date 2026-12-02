(** The physical publication ledger only grows. Every record-array
    transition appends one real event, even when that event is silent. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerGlobalState SourceSchedulerGlobalSteps.
Unset Implicit Arguments.
Module SourceSchedulerPublicationMeasure.
Section Payload.
Context(V:Type).
Theorem step rows n before event receipt after:SourceSchedulerGlobalSteps.Step V rows n before event receipt after->
 length(SourceSchedulerGlobalState.publications V before)<=length(SourceSchedulerGlobalState.publications V after) /\
 (length(SourceSchedulerGlobalState.publications V before)=length(SourceSchedulerGlobalState.publications V after)->
 SourceSchedulerGlobalState.records V after=SourceSchedulerGlobalState.records V before).
Proof.
 intro Run;destruct Run;cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalSteps.walked SourceSchedulerGlobalSteps.released
  SourceSchedulerGlobalSteps.published SourceSchedulerGlobalState.publications SourceSchedulerGlobalState.records];try(split;[lia|intro;reflexivity]).
 rewrite app_length;cbn[length];split;lia.
Qed.
End Payload.
End SourceSchedulerPublicationMeasure.
