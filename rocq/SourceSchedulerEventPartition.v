(** A merged scheduler history is distinct exactly as required by token
    accounting when its cursor and completed-publication projections are
    distinct. Cursor distinctness already comes from actual ref history;
    publication distinctness is supplied by the installation controller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerEventTokens SourceSchedulerCursorHistory
 SourceSchedulerCursorCalls SourceTypedRefProtocol SourceTypedRefRestrictedHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerEventPartition.
Module E:=SourceSchedulerEventTokens.
Module H:=SourceSchedulerCursorHistory.
Module C:=SourceSchedulerCursorCalls.
Module P:=SourceTypedRefProtocol.
Module R:=SourceTypedRefRestrictedHistory.
Fixpoint cursors events:=match events with
 |[]=>[]|E.Cursor key::rest=>key::cursors rest|_::rest=>cursors rest end.
Fixpoint publications events:=match events with
 |[]=>[]|E.Published key::rest=>key::publications rest|_::rest=>publications rest end.
Theorem cursor_member events:forall key,In key(cursors events)<->In(E.Cursor key)events.
Proof.
 induction events as[|event rest IH];intro key;[reflexivity|].
 destruct event;cbn[cursors In];rewrite IH;intuition congruence.
Qed.
Theorem publication_member events:forall key,In key(publications events)<->In(E.Published key)events.
Proof.
 induction events as[|event rest IH];intro key;[reflexivity|].
 destruct event;cbn[publications In];rewrite IH;intuition congruence.
Qed.
Theorem distinct events:NoDup(cursors events)->NoDup(publications events)->NoDup events.
Proof.
 induction events as[|event rest IH];intros CursorUnique PublishedUnique;[constructor|].
 destruct event as[key|key];cbn[cursors publications]in CursorUnique,PublishedUnique.
 - inversion CursorUnique as[|h hs Fresh Tail];subst h hs;constructor.
   + intro Member;apply Fresh;apply(proj2(cursor_member rest key));exact Member.
   + apply IH;assumption.
 - inversion PublishedUnique as[|h hs Fresh Tail];subst h hs;constructor.
   + intro Member;apply Fresh;apply(proj2(publication_member rest key));exact Member.
   + apply IH;assumption.
Qed.
Theorem with_cursor_history n trace out events:
 R.Runs(C.claim n)(P.initial 0)trace out->cursors events=H.records trace->
 NoDup(publications events)->NoDup events.
Proof.
 intros Run Projection Publications;destruct(H.initialized n trace out Run)as[cursor[Good[Bound[Records Unique]]]].
 apply distinct;[rewrite Projection;exact Unique|exact Publications].
Qed.
End SourceSchedulerEventPartition.
Print Assumptions SourceSchedulerEventPartition.with_cursor_history.
