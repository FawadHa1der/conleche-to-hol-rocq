(** Base construction and actual commit guards jointly establish the next
    executable worker view. No counter-injectivity oracle is supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceIndexDelta SourceBaseInsert SourceBaseBuilder
 SourceDeferredSlots SourceDeferredView SourceWorkerView SourceIndexTwin.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBuiltCommit.
Section Built.
Variables(predicted:SourceBaseInsert.PredictedSlots)(offs:list nat)(buckets:list(list(list nat))).
Variable shards:list(SourceBaseBuilder.BuiltShard predicted offs buckets).
Let B:=SourceBaseBuilder.buildBase predicted offs buckets shards.
Variables(hash:Name->nat)(slots:SourceDeferredBase.SourceDeferredBase.Slots).
Theorem commit fe L Q:SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->
 SourceDeferredSlots.commitOk hash B slots(SourceIndex.visibleBelow fe)L Q=true->
 SourceIndexBelow.Below(SourceIndexDelta.pushDelta L Q fe)/\
 SourceDeferredView.Agrees hash B slots(SourceIndexDelta.pushDelta L Q fe).
Proof.
 intros Below Agrees Checked;split;[apply SourceIndexDelta.delta_below;exact Below|].
 apply SourceDeferredView.commit;try assumption;apply SourceBaseBuilder.built_base_injective.
Qed.
Fixpoint commits(deltas:list(list ConstantInfo*list ProjTable))fe:option SourceIndex.Indexed:=match deltas with
 |[]=>Some fe|(L,Q)::rest=>if SourceDeferredSlots.commitOk hash B slots(SourceIndex.visibleBelow fe)L Q
   then commits rest(SourceIndexDelta.pushDelta L Q fe)else None end.
Theorem preserved deltas:forall fe out,SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->
 commits deltas fe=Some out->SourceIndexBelow.Below out/\SourceDeferredView.Agrees hash B slots out.
Proof.
 induction deltas as[|[L Q]rest IH];intros fe out Below Agrees Accepted.
 - injection Accepted;intro;subst out;split;assumption.
 - cbn[commits]in Accepted;destruct(SourceDeferredSlots.commitOk hash B slots(SourceIndex.visibleBelow fe)L Q)eqn:Checked;[|discriminate].
   destruct(commit fe L Q Below Agrees Checked)as[NextBelow NextAgrees].
   exact(IH _ out NextBelow NextAgrees Accepted).
Qed.
Theorem executable_view deltas out:commits deltas(SourceIndex.make Env_empty)=Some out->
 SourceIndexTwin.Twin(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow out))out.
Proof.
 intro Accepted;destruct(preserved deltas _ out SourceIndexBelow.initial(SourceDeferredView.initial hash B slots)Accepted)as[Below Agrees].
 apply SourceIndexTwin.worker;assumption.
Qed.
End Built.
End SourceBuiltCommit.
Print Assumptions SourceBuiltCommit.commit.
Print Assumptions SourceBuiltCommit.executable_view.
