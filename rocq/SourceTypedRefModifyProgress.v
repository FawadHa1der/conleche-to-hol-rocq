(** A sole pending modify caller on a modify-only reference can acquire
    the cell and release its exact callback value in two concrete ticks.
    This supplies a finite execution, without a fairness assumption. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefModifyOnly SourceTypedRefSingleWriter.
Unset Implicit Arguments.
Module SourceTypedRefModifyProgress.
Section Values.
Context(V R:Type).
Theorem occupied s who f value:
 SourceTypedRefProtocol.Good value s->SourceTypedRefModifyOnly.Only V R s->
 SourceTypedRefSingleWriter.Safe V R(Some(who,f))s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->SourceTypedRefProtocol.cell s=Some value.
Proof.
 intros Good Only Safe Waiting;unfold SourceTypedRefProtocol.Good in Good;destruct(SourceTypedRefProtocol.cell s)as[stored|]eqn:Cell.
 - destruct Good as[Equal _];subst stored;reflexivity.
 - destruct Good as[owner[Own Others]];pose proof(Only owner)as Phase;pose proof(Safe owner)as Permit.
   destruct(SourceTypedRefProtocol.threads s owner)as[| |g|held copied|g held|answer|next]eqn:At;
    cbn[SourceTypedRefProtocol.owned SourceTypedRefModifyOnly.Phase SourceTypedRefSingleWriter.SafePhase]in Own,Phase,Permit;try discriminate;try contradiction.
   injection Permit as Owner Callback;subst owner;rewrite Waiting in At;discriminate.
Qed.
Theorem ticks(s:SourceTypedRefProtocol.State V R)who f value:
 SourceTypedRefProtocol.cell s=Some value->SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists mid out,
 SourceTypedRefProtocol.tick who s=Some(mid,SourceTypedRefProtocol.Silent) /\
 SourceTypedRefProtocol.tick who mid=Some(out,SourceTypedRefProtocol.Modify who value(fst(f value))(snd(f value))) /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f value))).
Proof.
 intros Cell Waiting.
 exists(SourceTypedRefProtocol.mkState None(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads s)who(SourceTypedRefProtocol.HeldModify f value))).
 exists(SourceTypedRefProtocol.mkState(Some(snd(f value)))(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads s)who(SourceTypedRefProtocol.HeldModify f value))who(SourceTypedRefProtocol.Returned(inr(fst(f value)))))).
 split;[unfold SourceTypedRefProtocol.tick;rewrite Waiting,Cell;reflexivity|split].
 - unfold SourceTypedRefProtocol.tick;cbn[SourceTypedRefProtocol.threads];rewrite SourceTypedRefProtocol.same;reflexivity.
 - cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same.
Qed.
Theorem complete s who f value:
 SourceTypedRefProtocol.Good value s->SourceTypedRefModifyOnly.Only V R s->
 SourceTypedRefSingleWriter.Safe V R(Some(who,f))s->
 SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists mid out,
 SourceTypedRefProtocol.tick who s=Some(mid,SourceTypedRefProtocol.Silent) /\
 SourceTypedRefProtocol.tick who mid=Some(out,SourceTypedRefProtocol.Modify who value(fst(f value))(snd(f value))) /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f value))).
Proof. intros Good Only Safe Waiting;apply ticks;[exact(occupied s who f value Good Only Safe Waiting)|exact Waiting]. Qed.
End Values.
End SourceTypedRefModifyProgress.
Print Assumptions SourceTypedRefModifyProgress.complete.
