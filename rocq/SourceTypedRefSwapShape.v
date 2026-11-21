(** Exact pending-swap ownership before and after every typed reference
    transition. Tick never creates a pending swap, and a swap release
    removes its own pending operation. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourceTypedRefSwapShape.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Values.
Context(V R:Type).
Definition NoSwap(phase:P.Phase V R):=forall value,phase<>P.WaitingSwap value.
Lemma changed(s:P.State V R)owner phase cell:NoSwap phase->forall who value,
 P.threads(P.mkState cell(P.replace(P.threads s)owner phase))who=P.WaitingSwap value->
 who<>owner /\ P.threads s who=P.WaitingSwap value.
Proof.
 intros Empty who value At;cbn[P.threads]in At;destruct(Nat.eq_dec who owner)as[->|Different].
 - rewrite P.same in At;exfalso;exact(Empty value At).
 - rewrite P.other in At by exact Different;split;assumption.
Qed.
Theorem invoked(s:P.State V R)owner op out:NoSwap(H.waiting V R op)->
 H.invoke V R owner op s=Some out->forall who value,
 P.threads out who=P.WaitingSwap value->P.threads s who=P.WaitingSwap value.
Proof.
 intros Empty Run;unfold H.invoke in Run;destruct(P.threads s owner)as[| |f|v copied|f v|answer|v];try discriminate;
 injection Run as Out;subst out;unfold P.update;intros who value At;
 exact(proj2(changed s owner(H.waiting V R op)(P.cell s)Empty who value At)).
Qed.
Theorem survivor(s:P.State V R)owner out event:P.tick owner s=Some(out,event)->
 forall who value,P.threads out who=P.WaitingSwap value->P.threads s who=P.WaitingSwap value /\
 match event with P.Swapped caller _ _=>who<>caller|_=>True end.
Proof.
 intro Run;unfold P.tick in Run;destruct(P.threads s owner)as[| |f|v copied|f v|answer|value]eqn:Phase;try discriminate.
 - destruct(P.cell s)as[v|];injection Run as Out Event;subst out event;intros who next At.
   + destruct(changed s owner(P.HeldGet v false)None ltac:(intros;discriminate)who next At);split;[assumption|exact I].
   + split;[exact At|exact I].
 - destruct(P.cell s)as[v|];injection Run as Out Event;subst out event;intros who next At.
   + destruct(changed s owner(P.HeldModify f v)None ltac:(intros;discriminate)who next At);split;[assumption|exact I].
   + split;[exact At|exact I].
 - destruct copied;injection Run as Out Event;subst out event;intros who next At;unfold P.update in At.
   + destruct(changed s owner(P.Returned(inl v))(Some v)ltac:(intros;discriminate)who next At);split;[assumption|exact I].
   + destruct(changed s owner(P.HeldGet v true)(P.cell s)ltac:(intros;discriminate)who next At);split;[assumption|exact I].
 - injection Run as Out Event;subst out event;intros who next At.
   destruct(changed s owner(P.Returned(inr(fst(f v))))(Some(snd(f v)))ltac:(intros;discriminate)who next At);split;[assumption|exact I].
 - destruct(P.cell s)as[v|];injection Run as Out Event;subst out event;intros who next At.
   + destruct(changed s owner(P.Returned(inl v))(Some value)ltac:(intros;discriminate)who next At);split;assumption.
   + split;[exact At|exact I].
Qed.
Theorem swapped(s:P.State V R)owner out who old next:P.tick owner s=Some(out,P.Swapped who old next)->
 P.threads s who=P.WaitingSwap next.
Proof.
 unfold P.tick;destruct(P.threads s owner)as[| |f|v copied|f v|answer|value]eqn:Phase;try discriminate;
 try(destruct(P.cell s);discriminate);try(destruct copied;discriminate).
 destruct(P.cell s)as[v|];[|discriminate];intro Run;injection Run as Out Who Old Next;subst who next;exact Phase.
Qed.
End Values.
End SourceTypedRefSwapShape.
Print Assumptions SourceTypedRefSwapShape.survivor.
