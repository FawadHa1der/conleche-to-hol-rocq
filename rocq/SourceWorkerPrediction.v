(** Every actual accepting worker publishes precisely the names predicted
    from its declaration, in push order. No worker-result oracle. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceTrustStage SourceIndex SourceInstallSkel SourceSkelPush
 SourceSkelAppend SourceValueInstall SourceRecordInstall SourceWorkerView SourceWorkerResult
 CachedState CachedIndexedValues CachedYields CachedSkelImmediate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceWorkerPrediction.
Import BlockInstallation CachedState SourceInstallSkel.
Lemma value fe d ci vg:SourceValueInstall.valueStep fe d=Some(ret(ci,vg))->
 [ciSkel ci]=declCSkels d [].
Proof.
 destruct d as[cv|cv val hint|cv val|cv val|kind|block np|kind cv];cbn[SourceValueInstall.valueStep];try discriminate.
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[discriminate|].
   destruct(SourceValueInstall.guards fe cv val)as[e|[]];[discriminate|].
   intro H;inversion H;reflexivity.
 - destruct(CachedIndexedValues.header fe cv)as[e|[]];[discriminate|].
   intro H;inversion H;reflexivity.
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames);[discriminate|].
   destruct(SourceValueInstall.guards fe cv val)as[e|[]];[discriminate|].
   intro H;inversion H;reflexivity.
Qed.
Theorem skeleton mode fuel pins W d L Q vg:SourceSkelPush.skels W=[]->
 SourceRecordInstall.installStep mode fuel pins W d=ret(L,Q,vg)->map ciSkel L=rev(declCSkels d []).
Proof.
 intros Empty Run;unfold SourceRecordInstall.installStep in Run.
 destruct(SourceValueInstall.valueStep W d)as[[e|[ci group]]|]eqn:Value;try discriminate.
 - inversion Run;subst L Q vg;cbn[map];rewrite<-(value W d ci group Value);reflexivity.
 - destruct(SourceRecordInstall.immediate mode fuel pins W d empty)as[e|[next post]]eqn:Immediate;[discriminate|].
   inversion Run;subst L Q vg;rewrite map_rev.
   pose proof(CachedSkelImmediate.step mode fuel pins W d empty next post Immediate)as Skels.
   rewrite Empty in Skels;rewrite<-Skels;reflexivity.
Qed.
Theorem names mode fuel pins W d L Q vg:SourceSkelPush.skels W=[]->
 SourceRecordInstall.installStep mode fuel pins W d=ret(L,Q,vg)->map ci_name L=predictSlots d.
Proof.
 intros Empty Run;rewrite<-SourceSkelAppend.names,(skeleton mode fuel pins W d L Q vg Empty Run),map_rev;reflexivity.
Qed.
Theorem worker mode fuel pins missing ds hash B slots vis k d v L Q vg:
 nth_error ds k=Some d->nth_error vis k=Some v->
 SourceWorkerResult.workerRes mode fuel pins missing ds hash B slots vis k=ret(L,Q,vg)->
 map ci_name L=predictSlots d /\ length L=length(predictSlots d).
Proof.
 intros Decl Counter Run;rewrite(SourceWorkerResult.at_record _ _ _ _ _ _ _ _ _ _ _ _ Decl Counter)in Run.
 pose proof(names mode fuel pins(SourceWorkerView.make hash B slots v)d L Q vg eq_refl Run)as Names.
 split;[exact Names|apply(f_equal(@length Name))in Names;rewrite length_map in Names;exact Names].
Qed.
End SourceWorkerPrediction.
Print Assumptions SourceWorkerPrediction.worker.
