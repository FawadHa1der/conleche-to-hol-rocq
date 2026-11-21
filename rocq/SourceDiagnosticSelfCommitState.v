(** Commit's actual value fold retains its final arrays, including the
    first-error exits. Erasure is exactly the checked commit fold; this
    state is the input to stopWorkers, not a recomputed successful run. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceRecordInstall SourcePins CachedInstallDriver
 SourceDiagnosticFailure SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticWorkerResult
 SourceDiagnosticInstallPacket SourceDiagnosticParallelCommit SourceParallelCommit SourceConstructedParallel
 SourceDiagnosticSelfInstallState SourceDiagnosticCommitAcquire SourceDiagnosticInstallPublication
 SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel SourcePredictionLookup SourcePublishedCommit
 SourceDiagnosticSelfCommit SourceDiagnosticPromiseFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticSelfCommitState.
Module S:=SourceDiagnosticSelfInstallState.
Module A:=CachedInstallDriver.
Module O:=SourceDiagnosticParallelCommit.
Module F:=SourceDiagnosticFailure.
Module M:=SourceParallelCommit.
Module P:=SourceDiagnosticInstallPacket.
Module C:=SourceDiagnosticConstructedInstall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts owner:nat).
Definition States:=SourceDiagnosticCommitAcquire.States.
Definition Ref:=SourceDiagnosticCommitAcquire.Ref.
Definition finish states refs (out:O.Outcome):option(States*list Ref*O.Outcome):=Some(states,refs,out).
Definition project (out:option(States*list Ref*O.Outcome)):=option_map (fun result=>snd result)out.
Definition vis:=SourcePublishedCommit.counters ds hash parts.
Fixpoint loop states refs rest k i c fe pend:option(States*list Ref*O.Outcome):=match rest with
 |[]=>finish states refs(O.Verdict(inr(A.mkAccumulator i fe pend)))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then match S.step mode fuel pins ds hash parts owner states refs k with
     |Some(next,stored,((k',r),good))=>if k'=?k then
       if good then match r with
         |inl error=>finish next stored(O.Verdict(inl(F.CheckFailure error i)))
         |inr(L,Q,vg)=>loop next stored rest(S k)(S i)(c+length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then finish next stored(O.Mispredicted k i M.PredictedSlot)
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(A.mkAccumulator i fe pend)d with
         |inl error=>finish next stored(O.Verdict(inl error))|inr _=>finish next stored(O.Mispredicted k i M.AndPin)end
       else finish next stored(O.Mispredicted k i M.ResultIndex)
     |None=>None end
     else finish states refs(O.Mispredicted k i M.PredictedCounter)
   |None=>finish states refs(O.Mispredicted k i M.PredictedCounter)end end.
Definition run:=loop(fst(S.initial ds))(snd(S.initial ds))ds 0 0 0(SourceIndex.make Env_empty)[].

Theorem erase:forall rest states refs k i c fe pend,
 project(loop states refs rest k i c fe pend)=
 SourceDiagnosticSelfCommit.loop mode fuel pins ds hash parts owner states refs rest k i c fe pend.
Proof.
 induction rest as[|d rest IH];intros states refs k i c fe pend;[reflexivity|].
 cbn[loop SourceDiagnosticSelfCommit.loop];unfold SourceDiagnosticSelfCommit.vis;fold vis.
 destruct(nth_error vis k)as[v|];[|reflexivity];destruct(v=?c);[|reflexivity].
 destruct(S.step mode fuel pins ds hash parts owner states refs k)as[[[next stored][[index result]good]]|];[|reflexivity].
 destruct(index=?k);[|reflexivity];destruct good.
 - destruct result as[error|[[L Q]vg]];[reflexivity|apply IH].
 - destruct(SourcePins.andPinOk d);[reflexivity|].
   destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(A.mkAccumulator i fe pend)d);reflexivity.
Qed.
Theorem preserves:forall rest states refs k i c fe pend next stored verdict,
 SourceDiagnosticPromiseFrames.Ready states->
 loop states refs rest k i c fe pend=Some(next,stored,verdict)->SourceDiagnosticPromiseFrames.Ready next.
Proof.
 induction rest as[|d rest IH];intros states refs k i c fe pend next stored verdict Before Run.
 - injection Run as Equal _ _;subst next;exact Before.
 - cbn[loop]in Run;destruct(nth_error vis k)as[v|];
   [destruct(v=?c)|];try(injection Run as Equal _ _;subst next;exact Before).
   destruct(S.step mode fuel pins ds hash parts owner states refs k)as[[[out target][[index result]good]]|]eqn:Step;[|discriminate].
   pose proof(SourceDiagnosticPromiseFrames.step mode fuel pins ds hash parts states refs owner k out target ((index,result),good) Before Step)as After.
   destruct(index=?k);[destruct good|];try(injection Run as Equal _ _;subst next;exact After).
   + destruct result as[error|[[L Q]vg]];[injection Run as Equal _ _;subst next;exact After|].
     eapply IH;[exact After|exact Run].
   + destruct(SourcePins.andPinOk d);[injection Run as Equal _ _;subst next;exact After|].
     destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(A.mkAccumulator i fe pend)d);
     injection Run as Equal _ _;subst next;exact After.
Qed.
Theorem exact:project run=SourceDiagnosticSelfCommit.run mode fuel pins ds hash parts owner.
Proof. apply erase. Qed.
Theorem complete:0<parts->exists states refs,
 run=Some(states,refs,O.Verdict(SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds A.initial)) /\
 SourceDiagnosticPromiseFrames.Ready states.
Proof.
 intro Parts;pose proof exact as Erased;rewrite(SourceDiagnosticSelfCommit.serial mode fuel pins ds hash parts owner Parts)in Erased.
 destruct run as[[[states refs]out]|]eqn:Run;[|discriminate];cbn[project option_map]in Erased.
 injection Erased as Equal;subst out;exists states,refs;split;[reflexivity|].
 eapply preserves;[apply SourceDiagnosticPromiseFrames.initial|exact Run].
Qed.
End Program.
End SourceDiagnosticSelfCommitState.
Print Assumptions SourceDiagnosticSelfCommitState.complete.
