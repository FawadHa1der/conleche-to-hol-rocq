(** Indexed scheduler counter primitives, with the source missing-slot
    branch distinguished from an in-flight modify call. Every stored
    cell contains the same actual reference and its total ghost state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerCounterCells SourceSchedulerLabelledRef
 SourceSchedulerReplyMailbox SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCounterArrayCalls.
Inductive Start:=Missing|Started.
Definition initial values:=map SourceSchedulerCounterCells.initial values.
Definition Valid:=Forall SourceSchedulerCounterCells.Valid.
Definition request owner key token cells:=match nth_error cells key with
 |None=>Some(cells,Missing)|Some cell=>match SourceSchedulerCounterCells.request owner token cell with
  |None=>None|Some out=>Some(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key out,Started)end end.
Definition advance owner key cells:=match nth_error cells key with
 |None=>None|Some cell=>match SourceSchedulerCounterCells.advance owner cell with
  |None=>None|Some(out,event)=>Some(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key out,event)end end.
Definition deliver owner key cells:=match nth_error cells key with
 |None=>None|Some cell=>match SourceSchedulerCounterCells.deliver owner cell with
  |None=>None|Some(out,receipt)=>Some(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key out,receipt)end end.
Theorem initialized values:Valid(initial values).
Proof. induction values;cbn[initial map];constructor;[apply SourceSchedulerCounterCells.initialized|exact IHvalues]. Qed.
Lemma member cells key cell:Valid cells->nth_error cells key=Some cell->SourceSchedulerCounterCells.Valid cell.
Proof. intros All At;unfold Valid in All;rewrite Forall_forall in All;apply All;eapply nth_error_In;exact At. Qed.
Lemma updated cells:Valid cells->forall key cell,SourceSchedulerCounterCells.Valid cell->
 Valid(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key cell).
Proof.
 intro All;induction All;intros[|key]cell Good;cbn[ExportRoundsSet.set];constructor;assumption||apply IHAll;exact Good.
Qed.
Lemma same cells key old next:nth_error cells key=Some old->
 nth_error(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key next)key=Some next.
Proof.
 intro At;rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 assert(Inside:(key<?length cells)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
 rewrite Inside;reflexivity.
Qed.
Lemma other cells key next index:index<>key->
 nth_error(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key next)index=nth_error cells index.
Proof. intro Different;rewrite ExportRoundsSet.lookup;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem requested owner key token cells cell next:Valid cells->nth_error cells key=Some cell->
 SourceSchedulerLabelledRef.invoke owner token(SourceSchedulerCounterCells.counter cell)=Some next->
 exists out after,request owner key token cells=Some(out,Started) /\ nth_error out key=Some after /\
 SourceSchedulerCounterCells.counter after=next /\ Valid out.
Proof.
 intros All At Call;destruct(SourceSchedulerCounterCells.requested owner token cell next(member cells key cell All At)Call)
 as[after[Run[Counter Good]]].
 exists(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key after),after;split.
 - unfold request;rewrite At,Run;reflexivity.
 - split;[eapply same;exact At|split;[exact Counter|apply updated;assumption]].
Qed.
Theorem advanced owner key cells cell next event:Valid cells->nth_error cells key=Some cell->
 SourceSchedulerLabelledRef.advance owner(SourceSchedulerCounterCells.counter cell)=Some(next,event)->
 exists out after,advance owner key cells=Some(out,event) /\ nth_error out key=Some after /\
 SourceSchedulerCounterCells.counter after=next /\ Valid out.
Proof.
 intros All At Call;destruct(SourceSchedulerCounterCells.advanced owner cell next event(member cells key cell All At)Call)
 as[after[Run[Counter Good]]].
 exists(ExportRoundsSet.set SourceSchedulerCounterCells.Cell cells key after),after;split.
 - unfold advance;rewrite At,Run;reflexivity.
 - split;[eapply same;exact At|split;[exact Counter|apply updated;assumption]].
Qed.
Theorem delivered owner key cells out receipt:Valid cells->deliver owner key cells=Some(out,receipt)->Valid out.
Proof.
 intros All Run;unfold deliver in Run;destruct(nth_error cells key)as[cell|]eqn:At;[|discriminate].
 destruct(SourceSchedulerCounterCells.deliver owner cell)as[[after[index ready]]|]eqn:Call;[|discriminate].
 injection Run as Out Receipt;subst out;apply updated;[exact All|].
 exact(proj1(SourceSchedulerCounterCells.delivered owner cell after index ready(member cells key cell All At)Call)).
Qed.
Theorem missing owner key token cells:nth_error cells key=None->request owner key token cells=Some(cells,Missing).
Proof. intro At;unfold request;rewrite At;reflexivity. Qed.
Theorem initial_references values:map(fun cell=>SourceSchedulerLabelledRef.reference(SourceSchedulerCounterCells.counter cell))(initial values)=
 map SourceTypedRefProtocol.initial values.
Proof. unfold initial;rewrite map_map;reflexivity. Qed.
End SourceSchedulerCounterArrayCalls.
Print Assumptions SourceSchedulerCounterArrayCalls.requested.
Print Assumptions SourceSchedulerCounterArrayCalls.delivered.
