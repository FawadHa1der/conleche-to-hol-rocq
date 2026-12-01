(** An actual returned modify value either predates this tick or is
    produced by this tick's corresponding modify release event. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceTypedRefModifyReplyEvent.
Module P:=SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Theorem tick(s:P.State V R)caller out event who(answer:R):P.tick caller s=Some(out,event)->P.threads out who=P.Returned(inr answer)->
 P.threads s who=P.Returned(inr answer) \/ exists old next,event=P.Modify who old answer next.
Proof.
 intros Tick Reply;destruct(Nat.eq_dec who caller)as[->|Different].
 2:{left;rewrite<-(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different);exact Reply. }
 unfold P.tick in Tick;destruct(P.threads s caller)as[| |f|held copied|f held|value|next]eqn:Phase;try discriminate.
 - destruct(P.cell s)as[old|];injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
 - destruct(P.cell s)as[old|];injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
 - destruct copied;injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
   + unfold P.update in Reply;cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
 - injection Tick as Out Event;subst out event;cbn[P.threads]in Reply;rewrite P.same in Reply;injection Reply as Equal.
   right;exists held,(snd(f held));rewrite Equal;reflexivity.
 - destruct(P.cell s)as[old|];injection Tick as Out Event;subst out event.
   + cbn[P.threads]in Reply;rewrite P.same in Reply;discriminate.
   + rewrite Phase in Reply;discriminate.
Qed.
End Values.
End SourceTypedRefModifyReplyEvent.
