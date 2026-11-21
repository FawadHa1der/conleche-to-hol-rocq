(** Distinct publication records are derived from the actual interleaved
    array-reference history. No separate NoDup release-history premise
    is required to allocate one release frame per published record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceInstallPublicationArray SourceInstallPublicationHistory SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationLedger.
Module A:=SourceInstallPublicationArray.
Module H:=SourceInstallPublicationHistory.
Module P:=SourceTypedRefProtocol.
Fixpoint occurrences key(xs:list nat):=match xs with
 |[]=>0|head::rest=>if head=?key then S(occurrences key rest)else occurrences key rest end.
Lemma positive key xs:In key xs->0<occurrences key xs.
Proof.
 induction xs as[|head rest IH];intro Member;[contradiction|].
 cbn[occurrences];destruct(head=?key)eqn:Same;[lia|].
 apply Nat.eqb_neq in Same;destruct Member as[Equal|Member];[contradiction|apply IH;exact Member].
Qed.
Lemma distinct xs:(forall key,In key xs->occurrences key xs<=1)->NoDup xs.
Proof.
 induction xs as[|head rest IH];intro Bound;[constructor|constructor].
 - intro Member;pose proof(positive head rest Member)as Positive.
   pose proof(Bound head(or_introl eq_refl))as At;cbn[occurrences]in At;rewrite Nat.eqb_refl in At;lia.
 - apply IH;intros key Member;pose proof(Bound key(or_intror Member))as At.
   cbn[occurrences]in At;destruct(head=?key);lia.
Qed.
Section Payload.
Context(V:Type).
Fixpoint released(events:list(A.Event V)):=match events with
 |[]=>[]|(key,P.Swapped _ _ _)::rest=>key::released rest|_::rest=>released rest end.
Theorem selected_count key events:occurrences key(released events)=H.publications V(A.selected V key events).
Proof.
 induction events as[|[index event]rest IH];[reflexivity|].
 destruct event as[|owner value|owner old answer next|owner old next];cbn[released occurrences A.selected];
 destruct(index=?key);cbn[H.publications H.publication Nat.add];exact IH||f_equal;exact IH.
Qed.
Theorem member key events:In key(released events)->exists event,In(key,event)events.
Proof.
 induction events as[|[index event]rest IH];intro Member;[contradiction|].
 destruct event as[|owner value|owner old answer next|owner old next];cbn[released]in Member.
 - destruct(IH Member)as[event At];exists event;right;exact At.
 - destruct(IH Member)as[event At];exists event;right;exact At.
 - destruct(IH Member)as[event At];exists event;right;exact At.
 - destruct Member as[Equal|Member].
   + subst index;exists(P.Swapped owner old next);left;reflexivity.
   + destruct(IH Member)as[event At];exists event;right;exact At.
Qed.
Theorem unique n events out:A.Runs V(A.initial V n)events out->NoDup(released events).
Proof.
 intro Run;apply distinct;intros key Member;rewrite selected_count;apply(A.record_once V n events out Run key).
 destruct(member key events Member)as[event At];pose proof(A.event_inside V _ _ _ Run key event At)as Inside.
 unfold A.initial in Inside;rewrite repeat_length in Inside;exact Inside.
Qed.
End Payload.
End SourceInstallPublicationLedger.
Print Assumptions SourceInstallPublicationLedger.unique.
