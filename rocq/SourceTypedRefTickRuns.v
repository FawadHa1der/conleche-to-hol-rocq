(** Finite histories consisting solely of actual reference ticks.
    Completing an in-flight reader preserves every other caller's phase. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefThreadFrames SourceTypedRefModifyProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefTickRuns.
Section Values.
Context(V R:Type).
Inductive Runs:SourceTypedRefProtocol.State V R->list(nat*SourceTypedRefProtocol.Event V R)->SourceTypedRefProtocol.State V R->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s who event mid events out,SourceTypedRefProtocol.tick who s=Some(mid,event)->Runs mid events out->Runs s((who,event)::events)out.
Lemma append s first mid second out:Runs s first mid->Runs mid second out->Runs s(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem modify_two s who f value:
 SourceTypedRefProtocol.cell s=Some value->SourceTypedRefProtocol.threads s who=SourceTypedRefProtocol.WaitingModify f->exists out,
 Runs s[(who,SourceTypedRefProtocol.Silent);(who,SourceTypedRefProtocol.Modify who value(fst(f value))(snd(f value)))]out /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inr(fst(f value))).
Proof.
 intros Cell Waiting;destruct(SourceTypedRefModifyProgress.ticks V R s who f value Cell Waiting)as[mid[out[First[Second Reply]]]].
 exists out;split;[eapply more;[exact First|eapply more;[exact Second|constructor]]|exact Reply].
Qed.
Theorem release_get(s:SourceTypedRefProtocol.State V R)owner value:
 SourceTypedRefProtocol.threads s owner=SourceTypedRefProtocol.HeldGet value true->exists out,
 SourceTypedRefProtocol.tick owner s=Some(out,SourceTypedRefProtocol.Read owner value) /\ SourceTypedRefProtocol.cell out=Some value /\
 SourceTypedRefProtocol.threads out owner=SourceTypedRefProtocol.Returned(inl value) /\
 forall who,who<>owner->SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.threads s who.
Proof.
 intro Held;exists(SourceTypedRefProtocol.mkState(Some value)(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads s)owner(SourceTypedRefProtocol.Returned(inl value)))).
 split;[unfold SourceTypedRefProtocol.tick;rewrite Held;reflexivity|split;[reflexivity|split]].
 - cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same.
 - intros who Different;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.other;exact Different.
Qed.
Theorem reader s owner value copied:
 SourceTypedRefProtocol.threads s owner=SourceTypedRefProtocol.HeldGet value copied->exists events out,
 Runs s events out /\ length events<=2 /\ SourceTypedRefProtocol.cell out=Some value /\
 SourceTypedRefProtocol.threads out owner=SourceTypedRefProtocol.Returned(inl value) /\
 forall who,who<>owner->SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.threads s who.
Proof.
 intro Held;destruct copied.
 - destruct(release_get s owner value Held)as[out[Tick[Cell[Reply Frame]]]].
   exists[(owner,SourceTypedRefProtocol.Read owner value)],out;split;[eapply more;[exact Tick|constructor]|split;[cbn;lia|split;[exact Cell|split;assumption]]].
 - set(mid:=SourceTypedRefProtocol.update s owner(SourceTypedRefProtocol.HeldGet value true)).
   assert(First:SourceTypedRefProtocol.tick owner s=Some(mid,SourceTypedRefProtocol.Silent))by(unfold SourceTypedRefProtocol.tick;rewrite Held;reflexivity).
   assert(Middle:SourceTypedRefProtocol.threads mid owner=SourceTypedRefProtocol.HeldGet value true).
   { unfold mid,SourceTypedRefProtocol.update;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
   destruct(release_get mid owner value Middle)as[out[Second[Cell[Reply Frame]]]].
   exists[(owner,SourceTypedRefProtocol.Silent);(owner,SourceTypedRefProtocol.Read owner value)],out.
   split;[eapply more;[exact First|eapply more;[exact Second|constructor]]|split;[cbn;lia|split;[exact Cell|split;[exact Reply|]]]].
   intros who Different;rewrite Frame by exact Different;exact(SourceTypedRefThreadFrames.tick_other V R s owner mid SourceTypedRefProtocol.Silent First who Different).
Qed.
End Values.
End SourceTypedRefTickRuns.
Print Assumptions SourceTypedRefTickRuns.reader.
