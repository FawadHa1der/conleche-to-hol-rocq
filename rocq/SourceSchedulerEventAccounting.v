(** Event uniqueness and the computed dependency graph together justify
    every executed counter decrement. In particular the unguarded source
    zero reply occurs at most once per record, exactly at its last token. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceInstallDependencyCounts SourceSchedulerDependencyTokens
 SourceSchedulerEventTokens SourceSchedulerTokenRemoval SourceSchedulerTokenConsumption SourceSchedulerCountCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerEventAccounting.
Module D:=SourceInstallDependencyCounts.
Module T:=SourceSchedulerDependencyTokens.
Module E:=SourceSchedulerEventTokens.
Module R:=SourceSchedulerTokenRemoval.
Module C:=SourceSchedulerTokenConsumption.
Module Ref:=SourceSchedulerCountCalls.
Theorem complete hash base gate ds record owner events ref:
 NoDup events->Ref.Ready(D.value hash base gate ds record)ref->exists out remaining,
 C.run owner(E.labels hash base gate ds record events)ref=
 Some(out,C.replies(D.value hash base gate ds record)(length(E.labels hash base gate ds record events))) /\
 Ref.Ready(length remaining)out /\
 R.Pending(T.initial hash base gate ds record)(E.labels hash base gate ds record events)remaining /\
 D.value hash base gate ds record=length(E.labels hash base gate ds record events)+length remaining.
Proof.
 intros Unique Ready;rewrite<-(T.initial_size hash base gate ds record)in Ready|-*.
 apply C.complete;[apply T.initial_distinct|apply E.distinct;exact Unique|apply E.included|exact Ready].
Qed.
Theorem ready_once hash base gate ds record events first second:NoDup events->
 first<length(E.labels hash base gate ds record events)->second<length(E.labels hash base gate ds record events)->
 nth_error(C.replies(D.value hash base gate ds record)(length(E.labels hash base gate ds record events)))first=Some true->
 nth_error(C.replies(D.value hash base gate ds record)(length(E.labels hash base gate ds record events)))second=Some true->
 first=second.
Proof.
 intros Unique First Second FirstRead SecondRead.
 assert(Bound:length(E.labels hash base gate ds record events)<=D.value hash base gate ds record).
 {rewrite<-(T.initial_size hash base gate ds record);apply NoDup_incl_length;[apply E.distinct;exact Unique|apply E.included]. }
 eapply C.unique_ready;eassumption.
Qed.
End SourceSchedulerEventAccounting.
Print Assumptions SourceSchedulerEventAccounting.complete.
Print Assumptions SourceSchedulerEventAccounting.ready_once.
