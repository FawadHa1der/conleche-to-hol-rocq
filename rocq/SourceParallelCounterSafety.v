(** The actual finite commit loop cannot report a counter misprediction
    when its counters are computed by the source prediction pipeline. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceRecordInstall SourceWorkerResult SourceWorkerPrediction
 SourceInstallSkel SourceParallelCommit SourcePredictionAssembly SourcePredictionCoverage CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCounterSafety.
Import SourceParallelCommit SourceWorkerResult SourcePredictionAssembly SourcePredictionCoverage.
Definition Safe result:=match result with Mispredicted _ _ PredictedCounter=>False|_=>True end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(missing:BlockInstallation.BlockError).
Variables(ds:list Declaration)(hash:Name->nat)(B:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (slots:SourceDeferredBase.SourceDeferredBase.Slots)(vis:list nat)(replies:list(option nat)).
Theorem loop_safe rest:forall k i c fe pend,
 skipn k ds=rest->skipn k vis=prefixes(map(fun d=>length(SourceInstallSkel.predictSlots d))rest)c->
 Safe(loop mode fuel pins missing ds hash B slots vis replies rest k i c fe pend).
Proof.
 induction rest as[|d rest IH];intros k i c fe pend Ds Vis;[exact I|].
 assert(Decl:nth_error ds k=Some d)by(rewrite<-suffix_head,Ds;reflexivity).
 assert(Counter:nth_error vis k=Some c)by(rewrite<-suffix_head,Vis;reflexivity).
 cbn[loop];rewrite Counter,Nat.eqb_refl.
 destruct(nth_error replies k)as[[k'|]|];try exact I.
 destruct(k'=?k)eqn:Position;[apply Nat.eqb_eq in Position;subst k'|exact I].
 destruct(goodB ds hash B slots vis k(workerRes mode fuel pins missing ds hash B slots vis k)).
 - destruct(workerRes mode fuel pins missing ds hash B slots vis k)as[e|[[L Q]vg]]eqn:Worker;[exact I|].
   apply IH.
   + rewrite suffix_next,Ds;reflexivity.
   + rewrite suffix_next,Vis;cbn[map prefixes tl].
     rewrite(proj2(SourceWorkerPrediction.worker mode fuel pins missing ds hash B slots vis k d c L Q vg Decl Counter Worker));reflexivity.
 - destruct(SourcePins.SourcePins.andPinOk d);[exact I|].
   destruct(CachedInstallDriver.declStep(SourceRecordInstall.immediate mode fuel pins)
    (CachedInstallDriver.mkAccumulator i fe pend)d);exact I.
Qed.
End Program.
Theorem run_safe mode fuel pins missing ds hash B slots parts replies:0<parts->
 Safe(run mode fuel pins missing ds hash B slots(visibility(assemble(predictions ds hash parts)))replies).
Proof.
 intro Parts;unfold run;apply loop_safe;[reflexivity|].
 cbn[skipn];apply counters;exact Parts.
Qed.
End SourceParallelCounterSafety.
Print Assumptions SourceParallelCounterSafety.run_safe.
