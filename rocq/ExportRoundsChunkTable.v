(** Actual round table storage: initial values, late-slot numbers and done bytes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsChunkTable.
Record CTab(A:Type):=mkCTab{initial:list A;late:list nat;slots:list nat;values:list A;done:list nat}.
Arguments initial{A}_ . Arguments late{A}_ . Arguments slots{A}_ .
Arguments values{A}_ . Arguments done{A}_ .
Definition byteN(a:list nat)i:=nth i a 0.
Definition lateVal A(values:list A)done slot:=if byteN done slot=?1 then nth_error values slot else None.
Definition slotGet A(initial:list A)late slots values done k:=
 match nth_error initial k with
 |None=>None|Some value=>if byteN late k=?1 then lateVal A values done(nth k slots 0)else Some value end.
Definition get A(t:CTab A)k:=slotGet A(initial t)(late t)(slots t)(values t)(done t)k.
Definition full A(t:CTab A):=(length(done t)=?length(values t))&&forallb(fun b=>b=?1)(done t).
Definition blank A:=mkCTab A[][][][][].
Theorem full_iff A(t:CTab A):full A t=true<->length(done t)=length(values t)/\Forall(fun b=>b=1)(done t).
Proof.
 unfold full;rewrite Bool.andb_true_iff,Nat.eqb_eq,forallb_forall,Forall_forall.
 split;intros[Len All];split;[exact Len| |exact Len|];intros x Inside;specialize(All x Inside);apply Nat.eqb_eq;exact All.
Qed.
Lemma nth_one bytes slot:Forall(fun b=>b=1)bytes->slot<length bytes->nth slot bytes 0=1.
Proof. intros All Inside;rewrite Forall_forall in All;apply All;apply nth_In;exact Inside. Qed.
Theorem full_late A(t:CTab A)slot:full A t=true->slot<length(values t)->
 lateVal A(values t)(done t)slot=nth_error(values t)slot.
Proof.
 intros Full Inside;apply full_iff in Full as[Length All];unfold lateVal,byteN.
 rewrite(nth_one(done t)slot All ltac:(lia));reflexivity.
Qed.
Definition SlotsOK A(t:CTab A):=forall k,k<length(initial t)->byteN(late t)k=1->nth k(slots t)0<length(values t).
Theorem complete A(t:CTab A)k:SlotsOK A t->full A t=true->k<length(initial t)->exists value,get A t k=Some value.
Proof.
 intros Slots Full Inside;unfold get,slotGet.
 destruct(nth_error(initial t)k)eqn:Initial.
 - destruct(byteN(late t)k=?1)eqn:Late.
   + apply Nat.eqb_eq in Late;rewrite(full_late A t(nth k(slots t)0)Full(Slots k Inside Late)).
     destruct(nth_error(values t)(nth k(slots t)0))eqn:Value;[eauto|].
     apply nth_error_None in Value;pose proof(Slots k Inside Late);lia.
   + eauto.
 - apply nth_error_None in Initial;lia.
Qed.
Theorem blank_full A:full A(blank A)=true.
Proof. reflexivity. Qed.
End ExportRoundsChunkTable.
Print Assumptions ExportRoundsChunkTable.full_iff.
Print Assumptions ExportRoundsChunkTable.complete.
