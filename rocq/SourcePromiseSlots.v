(** The source slotChunk creates one unresolved promise per slot.
    A slot thunk observes result?.get followed by getD: unresolved and
    dropped promises are kept distinct here. Publication executes the
    computed promise protocol, and only its own array entry changes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseAtomic ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseSlots.
Module P:=SourcePromiseProtocol.
Module C:=SourcePromiseAtomic.
Section Payload.
Context(A:Type)(default:A).
Definition chunk lo hi:list(P.State A):=repeat(P.initial A)(hi-lo).
Definition read(s:P.State A):option A:=match P.stored A s with
 |None=>None|Some None=>Some default|Some(Some value)=>Some value end.
Definition publish w k value(states:list(P.State A)):=match nth_error states k with
 |None=>Some states|Some state=>match C.run A w(Some value)state with
   |None=>None|Some out=>Some(ExportRoundsSet.set(P.State A)states k out)end end.
Theorem publish_size w k value states out:publish w k value states=Some out->length out=length states.
Proof.
 unfold publish;destruct(nth_error states k)as[state|];[destruct(C.run A w(Some value)state)as[next|]|];
 intro Run;try discriminate;inversion Run;subst out;[apply ExportRoundsSet.size|reflexivity].
Qed.
Lemma size lo hi:length(chunk lo hi)=hi-lo.
Proof. unfold chunk;apply repeat_length. Qed.
Lemma initial_unresolved:read(P.initial A)=None.
Proof. reflexivity. Qed.
Lemma dropped:read(P.mkState A(Some None)None(fun _=>P.Idle A))=Some default.
Proof. reflexivity. Qed.
Theorem complete w k value states state:nth_error states k=Some state->P.Good A state->P.mutex A state=None->
 (P.threads A state w=P.Idle A \/ P.threads A state w=P.Done A)->exists out next,
 publish w k value states=Some next /\ nth_error next k=Some out /\ P.Runs A state out /\ P.Good A out /\
 P.stored A out=C.first A(P.stored A state)(Some value) /\ P.mutex A out=None /\ P.threads A out w=P.Done A /\
 (forall j,j<>k->nth_error next j=nth_error states j).
Proof.
 intros At Good Lock Phase;destruct(C.complete_good A w(Some value)state Good Lock Phase)
 as[out[Run[Trace[Valid[Stored[Unlocked Done]]]]]].
 assert(Inside:k<length states)by(apply nth_error_Some;rewrite At;discriminate).
 exists out,(ExportRoundsSet.set(P.State A)states k out);split.
 - unfold publish;rewrite At,Run;reflexivity.
 - split.
   + rewrite ExportRoundsSet.lookup,Nat.eqb_refl;assert(Bound:(k<?length states)=true)by(apply Nat.ltb_lt;exact Inside).
     rewrite Bound;reflexivity.
   + split;[exact Trace|split;[exact Valid|split;[exact Stored|split;[exact Unlocked|split;[exact Done|]]]]].
     intros j Different;rewrite ExportRoundsSet.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
Qed.
Theorem unresolved_publication w k value states state:nth_error states k=Some state->
 P.Good A state->P.stored A state=None->P.mutex A state=None->
 (P.threads A state w=P.Idle A \/ P.threads A state w=P.Done A)->exists next out,
 publish w k value states=Some next /\ nth_error next k=Some out /\ read out=Some value /\
 (forall j,j<>k->nth_error next j=nth_error states j).
Proof.
 intros At Good Empty Lock Phase;destruct(complete w k value states state At Good Lock Phase)
 as[out[next[Run[Written[Trace[Valid[Stored[Unlocked[Done Others]]]]]]]]].
 exists next,out;split;[exact Run|split;[exact Written|split;[|exact Others]]].
 unfold read;rewrite Stored,Empty;reflexivity.
Qed.
End Payload.
End SourcePromiseSlots.
Print Assumptions SourcePromiseSlots.unresolved_publication.
