(** A reference used only by modifyGet has no outstanding readers or
    swaps. Together with a cleared writer permission this derives actual
    invocation availability, without an extra quiescence premise. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSingleWriter.
Unset Implicit Arguments.
Module SourceTypedRefModifyOnly.
Section Values.
Context(V R:Type).
Definition Phase(p:SourceTypedRefProtocol.Phase V R):Prop:=match p with
 |SourceTypedRefProtocol.WaitingGet|SourceTypedRefProtocol.HeldGet _ _|SourceTypedRefProtocol.WaitingSwap _=>False|_=>True end.
Definition Only(s:SourceTypedRefProtocol.State V R):=forall who,Phase(SourceTypedRefProtocol.threads s who).
Lemma replaced s who phase value:Only s->Phase phase->
 Only(SourceTypedRefProtocol.mkState value(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads s)who phase)).
Proof.
 intros Before Current other;cbn[SourceTypedRefProtocol.threads];destruct(Nat.eq_dec other who)as[Equal|Different].
 - subst other;rewrite SourceTypedRefProtocol.same;exact Current.
 - rewrite SourceTypedRefProtocol.other by exact Different;apply Before.
Qed.
Theorem initial value:Only(SourceTypedRefProtocol.initial(V:=V)(R:=R)value).
Proof. intro who;exact I. Qed.
Theorem invoked s who f out:Only s->SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.ModifyGet f)s=Some out->Only out.
Proof.
 intros Before Call;unfold SourceTypedRefHistory.invoke in Call;destruct(SourceTypedRefProtocol.threads s who);try discriminate;
 injection Call as Out;subst out;unfold SourceTypedRefProtocol.update;apply replaced;[exact Before|exact I|exact Before|exact I].
Qed.
Theorem ticked s who out event:Only s->SourceTypedRefProtocol.tick who s=Some(out,event)->Only out.
Proof.
 intros Before Run;pose proof(Before who)as Current;unfold SourceTypedRefProtocol.tick in Run.
 destruct(SourceTypedRefProtocol.threads s who)as[| |f|value copied|f value|answer|next];cbn[Phase]in Current;try contradiction;try discriminate.
 - destruct(SourceTypedRefProtocol.cell s);injection Run as Out Event;subst out event;[apply replaced;[exact Before|exact I]|exact Before].
 - injection Run as Out Event;subst out event;apply replaced;[exact Before|exact I].
Qed.
Theorem quiet s who:Only s->SourceTypedRefSingleWriter.Safe V R None s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.Idle\/exists reply,SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.Returned reply.
Proof.
 intros Before Safe;pose proof(Before who)as Current;pose proof(Safe who)as Writer.
 destruct(SourceTypedRefProtocol.threads s who);cbn[Phase SourceTypedRefSingleWriter.SafePhase]in *;try contradiction;try discriminate;[left;reflexivity|right;eexists;reflexivity].
Qed.
Theorem available s who op:Only s->SourceTypedRefSingleWriter.Safe V R None s->exists out,SourceTypedRefHistory.invoke V R who op s=Some out.
Proof.
 intros Before Safe;destruct(quiet s who Before Safe)as[Idle|[reply Returned]];unfold SourceTypedRefHistory.invoke;[rewrite Idle|rewrite Returned];eexists;reflexivity.
Qed.
Theorem occupied s value:Only s->SourceTypedRefSingleWriter.Safe V R None s->SourceTypedRefProtocol.Good value s->SourceTypedRefProtocol.cell s=Some value.
Proof.
 intros Before Safe Good;unfold SourceTypedRefProtocol.Good in Good;destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - destruct Good as[Equal _];subst stored;reflexivity.
 - destruct Good as[who[Own Others]];destruct(quiet s who Before Safe)as[Idle|[reply Returned]];[rewrite Idle in Own|rewrite Returned in Own];discriminate.
Qed.
End Values.
End SourceTypedRefModifyOnly.
Print Assumptions SourceTypedRefModifyOnly.available.
Print Assumptions SourceTypedRefModifyOnly.occupied.
