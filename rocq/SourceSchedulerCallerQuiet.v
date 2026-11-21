(** A primitive caller with no pending operation has an available own
    reference phase. Dispatch suspends that obligation; raw waiting steps
    preserve it when present, and actual resumption restores it. *)
From ConLeche Require Import SourceTypedRefQuiet SourceTypedRefProtocol SourceTypedRefAwait
 SourceSchedulerTreeModifyCaller SourceSchedulerCountReadCaller SourceSchedulerCountModifyCaller
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceDeferredTreeAwait SourceDeferredCountAwait
 SourceDeferredCountModifyAwait SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerCallerQuiet.
Section Payload.
Context(V:Type)(who:nat).
Definition Tree(s:SourceSchedulerTreeModifyCaller.State V):Prop:=match SourceSchedulerTreeModifyCaller.control V s with
 |SourceSchedulerTreeModifyCaller.Running _=>SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))who)
 |_=>True end.
Definition Read(s:SourceSchedulerCountReadCaller.State V):Prop:=match SourceSchedulerCountReadCaller.control V s with
 |SourceSchedulerCountReadCaller.Running _=>SourceTypedRefQuiet.Quiet nat unit(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountReadCaller.shared V s)))who)
 |_=>True end.
Definition Count(s:SourceSchedulerCountModifyCaller.State V):Prop:=match SourceSchedulerCountModifyCaller.control V s with
 |SourceSchedulerCountModifyCaller.Running _=>SourceTypedRefQuiet.Quiet nat unit(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)))who)
 |_=>True end.
Theorem tree hash base gate ds jobs s out:SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->Tree s->Tree out.
Proof.
 intro Run;destruct Run as[s records next raw At Permit Call|s next raw At Permit Call|s next Actual Frame|s next Actual Frame|s records next At Reply|s next answer At Reply];intro Before;try exact I.
 - unfold Tree in *;cbn[SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared];destruct(SourceSchedulerTreeModifyCaller.control V s);try exact I;rewrite Frame;exact Before.
 - unfold Tree in *;cbn[SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared];destruct(SourceSchedulerTreeModifyCaller.control V s);try exact I.
   eapply SourceTypedRefQuiet.history;[exact(proj2(SourceDeferredTreeAwait.projection SourceDeferredRefCalls.popTree who _ _ Actual))|exact Before].
 - right;eexists;exact Reply.
 - right;eexists;exact Reply.
Qed.
Theorem read hash base gate ds jobs s out:SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out->Read s->Read out.
Proof.
 intro Run;destruct Run as[s next raw At Call|s next Actual Frame|s next Actual Frame|s next value At Reply];intro Before;try exact I.
 - unfold Read in *;cbn[SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared];destruct(SourceSchedulerCountReadCaller.control V s);try exact I;rewrite Frame;exact Before.
 - unfold Read in *;cbn[SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared];destruct(SourceSchedulerCountReadCaller.control V s);try exact I.
   eapply SourceTypedRefQuiet.history;[exact(proj2(SourceDeferredCountAwait.projection who _ _ Actual))|exact Before].
 - right;eexists;exact Reply.
Qed.
Theorem count hash base gate ds jobs s out:SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out->Count s->Count out.
Proof.
 intro Run;destruct Run as[s op next raw At Permit Call|s next Actual Frame|s next Actual Frame|s op next At Reply];intro Before;try exact I.
 - unfold Count in *;cbn[SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared];destruct(SourceSchedulerCountModifyCaller.control V s);try exact I;rewrite Frame;exact Before.
 - unfold Count in *;cbn[SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared];destruct(SourceSchedulerCountModifyCaller.control V s);try exact I.
   eapply SourceTypedRefQuiet.history;[exact(proj2(SourceDeferredCountModifyAwait.projection(SourceSchedulerCountModifyCaller.callback SourceSchedulerCountModifyCaller.Subtract)who _ _ Actual))|exact Before].
 - right;eexists;exact Reply.
Qed.
End Payload.
End SourceSchedulerCallerQuiet.
Print Assumptions SourceSchedulerCallerQuiet.tree.
Print Assumptions SourceSchedulerCallerQuiet.read.
Print Assumptions SourceSchedulerCallerQuiet.count.
