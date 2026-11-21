(** A mutex-controlled reference permits one writer callback while
    arbitrary reader calls remain in flight. Its actual modify release
    identifies that callback and clears every pending writer. This does
    not require readers or the whole reference to be quiescent. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory.
Import SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceTypedRefSingleWriter.
Section Values.
Context(V R:Type).
Definition Permit:Type:=option(nat*(V->R*V))%type.
Definition SafePhase(permit:Permit)who(p:Phase V R):Prop:=match p with
 |WaitingModify f|HeldModify f _=>permit=Some(who,f)
 |WaitingSwap _=>False|_=>True end.
Definition Safe permit(s:State V R):=forall who,SafePhase permit who(threads s who).
Definition Allowed(permit:Permit)(who:nat)(op:SourceTypedRefHistory.Request V R):Prop:=match op with
 |SourceTypedRefHistory.Get=>True
 |SourceTypedRefHistory.ModifyGet f=>permit=Some(who,f)
 |SourceTypedRefHistory.Swap _=>False end.
Lemma replaced permit s who phase value:Safe permit s->SafePhase permit who phase->
 Safe permit(mkState value(replace(threads s)who phase)).
Proof.
 intros Before Current other;cbn[threads];destruct(Nat.eq_dec other who)as[Equal|Different].
 - subst other;rewrite same;exact Current.
 - rewrite SourceTypedRefProtocol.other by exact Different;apply Before.
Qed.
Theorem invoked permit who op s out:Safe permit s->Allowed permit who op->
 SourceTypedRefHistory.invoke V R who op s=Some out->Safe permit out.
Proof.
 intros Before Call Run;unfold SourceTypedRefHistory.invoke in Run;destruct(threads s who);try discriminate;
 injection Run as Out;subst out;unfold update;apply replaced;[exact Before|destruct op;exact Call|exact Before|destruct op;exact Call].
Qed.
Theorem no_writer permit s:Safe None s->Safe permit s.
Proof.
 intros Before who;pose proof(Before who)as Current;destruct(threads s who);cbn[SafePhase]in *;try exact I;discriminate||contradiction.
Qed.
Lemma cleared permit s who f value phase:Safe permit s->permit=Some(who,f)->SafePhase None who phase->
 Safe None(mkState value(replace(threads s)who phase)).
Proof.
 intros Before Owner Current other;cbn[threads];destruct(Nat.eq_dec other who)as[Equal|Different].
 - subst other;rewrite same;exact Current.
 - rewrite SourceTypedRefProtocol.other by exact Different;pose proof(Before other)as Old.
   destruct(threads s other);cbn[SafePhase]in *;try exact I;try contradiction;
   rewrite Owner in Old;injection Old as Equal Callback;congruence.
Qed.
Definition Outcome permit out(event:Event V R):Prop:=match event with
 |Modify who old answer next=>exists f,permit=Some(who,f) /\ (answer,next)=f old /\ Safe None out
 |Swapped _ _ _=>False|_=>Safe permit out end.
Theorem ticked permit who s out event:Safe permit s->tick who s=Some(out,event)->Outcome permit out event.
Proof.
 intros Before Run;pose proof(Before who)as Current;unfold tick in Run.
 destruct(threads s who)as[| |f|value copied|f value|answer|next]eqn:Thread;try discriminate.
 - destruct(cell s);injection Run as Out Event;subst out event;cbn[Outcome];[apply replaced;[exact Before|exact I]|exact Before].
 - destruct(cell s);injection Run as Out Event;subst out event;cbn[Outcome];[apply replaced;[exact Before|exact Current]|exact Before].
 - destruct copied;injection Run as Out Event;subst out event;cbn[Outcome];unfold update;
   apply replaced;[exact Before|exact I|exact Before|exact I].
 - injection Run as Out Event;subst out event;cbn[Outcome];exists f;split;[exact Current|split].
   + symmetry;apply surjective_pairing.
   + eapply cleared;[exact Before|exact Current|exact I].
 - contradiction.
Qed.
Theorem initialized permit value:Safe permit(initial value).
Proof. intro who;exact I. Qed.
End Values.
End SourceTypedRefSingleWriter.
Print Assumptions SourceTypedRefSingleWriter.ticked.
Print Assumptions SourceTypedRefSingleWriter.no_writer.
