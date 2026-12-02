(** Pending reference phases are attached to their actual actor control.
    This invariant licenses foreign-holder ticks when constructing a finite
    live call, without assuming that its selected cell is initially full. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory
 SourceLiveReferenceWrites SourceTypedRefProtocol SourceTypedRefGetCall
 SourceTypedRefThreadFrames SourceTypedRefHistory ExportRoundsSet.
Unset Implicit Arguments.
Module SourceLivePendingCoherence.
Definition Busy (cell:SourceTypedRefProtocol.State nat unit) owner:=
 match SourceTypedRefProtocol.threads cell owner with
 |SourceTypedRefProtocol.Idle|SourceTypedRefProtocol.Returned _=>False|_=>True end.
Lemma available cell owner:~Busy cell owner->SourceTypedRefGetCall.Available nat unit owner cell.
Proof.
 unfold Busy,SourceTypedRefGetCall.Available;destruct(SourceTypedRefProtocol.threads cell owner)eqn:Phase;
 intro Free;try(left;reflexivity);try(right;eexists;reflexivity);exfalso;apply Free;exact I.
Qed.
Lemma available_not_busy cell owner:SourceTypedRefGetCall.Available nat unit owner cell->~Busy cell owner.
Proof. intros[Idle|[answer Returned]];unfold Busy;rewrite Idle||rewrite Returned;tauto. Qed.
Lemma tick_busy cell owner out event:SourceTypedRefProtocol.tick owner cell=Some(out,event)->Busy cell owner.
Proof. unfold SourceTypedRefProtocol.tick,Busy;destruct(SourceTypedRefProtocol.threads cell owner);intro Tick;try discriminate;exact I. Qed.
Lemma updated_lookup field index s raw other position found:
 nth_error(SourceLiveMachine.refs other(SourceLiveMachine.update field index s raw))position=Some found->
 (other=field /\ position=index /\ found=raw) \/ nth_error(SourceLiveMachine.refs other s)position=Some found.
Proof.
 destruct field,other;cbn[SourceLiveMachine.update SourceLiveMachine.replace SourceLiveMachine.refs SourceLiveReferenceWrites.current SourceLiveReferenceWrites.starts].
 all:try(intro At;right;exact At).
 all:rewrite ExportRoundsSet.lookup;destruct(position=?index)eqn:Same.
 all:try(intro At;right;exact At).
 all:match goal with |- (if ?inside then _ else _)=_ -> _=>destruct inside eqn:Inside end.
 all:intro At;try discriminate;left;apply Nat.eqb_eq in Same;injection At as Equal;repeat split;congruence.
Qed.
Section Result.
Context(T:Type).
Definition Coherent(s:SourceLiveMachine.State T):=forall owner field index cell,
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some cell->
 Busy cell owner->SourceLiveMachine.pending T(SourceLiveMachine.actors T s owner)field index.
Lemma pending_unique control field index other position:
 SourceLiveMachine.pending T control field index->SourceLiveMachine.pending T control other position->
 field=other /\ index=position.
Proof. destruct control;cbn[SourceLiveMachine.pending];intros First Second;try contradiction;destruct First,Second;split;congruence. Qed.
Lemma local s owner next:Coherent s->
 (forall field index,SourceLiveMachine.pending T(SourceLiveMachine.actors T s owner)field index->SourceLiveMachine.pending T next field index)->
 Coherent(SourceLiveMachine.local T s owner next).
Proof.
 intros Good Extend who field index cell At Held;destruct(Nat.eq_dec who owner)as[Equal|Different].
 - subst who;rewrite SourceLiveCommandHistory.local_same;apply Extend;eapply Good;[exact At|exact Held].
 - rewrite SourceLiveCommandHistory.local_other by exact Different;eapply Good;[exact At|exact Held].
Qed.
Lemma enter s owner program next:Coherent s->SourceLiveMachine.actors T s owner=SourceLiveMachine.Running T program->
 Coherent(SourceLiveMachine.local T s owner next).
Proof. intros Good Running;apply local;[exact Good|intros field index Pending;rewrite Running in Pending;contradiction]. Qed.
Lemma running_available s owner program:Coherent s->SourceLiveMachine.actors T s owner=SourceLiveMachine.Running T program->
 forall field index cell,nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some cell->SourceTypedRefGetCall.Available nat unit owner cell.
Proof. intros Good Running field index cell At;apply available;intro Held;pose proof(Good owner field index cell At Held)as Pending;rewrite Running in Pending;exact Pending. Qed.
Lemma changed s field index old raw:Coherent s->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some old->
 (forall who,Busy raw who->SourceLiveMachine.pending T(SourceLiveMachine.actors T s who)field index)->
 Coherent(SourceLiveMachine.changed T s field index raw).
Proof.
 intros Good At New who other position found Lookup Held;cbn[SourceLiveMachine.changed SourceLiveMachine.actors]in *.
 destruct(updated_lookup field index(SourceLiveMachine.live T s)raw other position found Lookup)as[[Field[Index Cell]]|Old].
 - subst other position found;apply New;exact Held.
 - eapply Good;[exact Old|exact Held].
Qed.
Lemma changed_by s owner field index old raw:Coherent s->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some old->
 SourceLiveMachine.pending T(SourceLiveMachine.actors T s owner)field index->
 (forall who,who<>owner->SourceTypedRefProtocol.threads raw who=SourceTypedRefProtocol.threads old who)->
 Coherent(SourceLiveMachine.changed T s field index raw).
Proof.
 intros Good At Pending Others;apply changed with(old:=old);[exact Good|exact At|].
 intros who Held;destruct(Nat.eq_dec who owner)as[Equal|Different];[subst who;exact Pending|].
 apply Good with(cell:=old);[exact At|unfold Busy in *;rewrite Others in Held by exact Different;exact Held].
Qed.
Lemma returned s owner field index cell answer next:Coherent s->
 SourceLiveMachine.pending T(SourceLiveMachine.actors T s owner)field index->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some cell->
 SourceTypedRefProtocol.threads cell owner=SourceTypedRefProtocol.Returned answer->
 Coherent(SourceLiveMachine.local T s owner(SourceLiveMachine.Running T next)).
Proof.
 intros Good Pending At Reply who other position found Lookup Held.
 destruct(Nat.eq_dec who owner)as[Equal|Different].
 - subst who;pose proof(Good owner other position found Lookup Held)as Waiting.
   destruct(pending_unique _ field index other position Pending Waiting)as[Field Index];subst other position.
   change(nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some found)in Lookup.
   rewrite At in Lookup;injection Lookup as Cell;subst found;unfold Busy in Held;rewrite Reply in Held;contradiction.
 - rewrite SourceLiveCommandHistory.local_other by exact Different;eapply Good;[exact Lookup|exact Held].
Qed.
End Result.
End SourceLivePendingCoherence.
