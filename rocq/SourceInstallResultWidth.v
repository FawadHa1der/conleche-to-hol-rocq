(** An actual successful install returns exactly the predicted number of
    constants. The statement covers all declarations and uses the real empty
    worker-local environment; it does not assume the install succeeds. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceValueInstall SourceRecordInstall SourceDiagnosticRecordInstall
 SourceInstallSkel SourceSkelPush CachedSkelImmediate CachedState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallResultWidth.
Lemma value fe d ci group:SourceValueInstall.valueStep fe d=Some(inr(ci,group))->length(SourceInstallSkel.predictSlots d)=1.
Proof.
 destruct d;cbn[SourceValueInstall.valueStep];try discriminate;intro Run;reflexivity.
Qed.
Theorem installed mode fuel pins fe d constants tables group:
 env_consts(SourceIndex.environment fe)=[]->SourceRecordInstall.installStep mode fuel pins fe d=inr(constants,tables,group)->
 length constants=length(SourceInstallSkel.predictSlots d).
Proof.
 intros Empty Run;unfold SourceRecordInstall.installStep in Run.
 destruct(SourceValueInstall.valueStep fe d)as[[error|[ci vg]]|]eqn:Value.
 - discriminate.
 - injection Run as Cs Ts Group;subst constants tables group;cbn[length];symmetry;eapply value;exact Value.
 - destruct(SourceRecordInstall.immediate mode fuel pins fe d CachedState.empty)as[error|[next cache]]eqn:Step;[discriminate|].
   injection Run as Cs Ts Group;subst constants tables group.
   pose proof(CachedSkelImmediate.step mode fuel pins fe d CachedState.empty next cache Step)as Skeleton.
   unfold SourceSkelPush.skels,SourceInstallSkel.envSkels in Skeleton;rewrite Empty in Skeleton;cbn[map]in Skeleton.
   unfold SourceInstallSkel.predictSlots;rewrite !length_rev,length_map,<-Skeleton,length_map;reflexivity.
Qed.
Theorem diagnostic mode fuel pins fe d constants tables group:
 env_consts(SourceIndex.environment fe)=[]->SourceDiagnosticRecordInstall.installStep mode fuel pins fe d=inr(constants,tables,group)->
 length constants=length(SourceInstallSkel.predictSlots d).
Proof. intros Empty Run;eapply installed;[exact Empty|apply SourceDiagnosticRecordInstall.accepted;exact Run]. Qed.
End SourceInstallResultWidth.
