(** Recover the indexed value group at the pointer returned by the original
    install_value. Constant headers, parameters and values are decoded from
    the staged data. The kind must be one of the three source tags. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLErecPreserved AguaLInstallValueGuard AguaLInstallValueEntry
  AguaCheckerSourceProgram AguaCheckerErecAlloc AguaCheckerDlpCopy AguaCheckerErecCi
  AguaCheckerErecVg AguaCheckerErecProtection AguaCheckerInstallValueOwned
  AguaLEnvRec AguaLEnvRecReadback AguaLEnvRecCi.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLErecAllocMeaning
  AguaLErecInitializedPool AguaLErecPreserved AguaLEnvRec AguaLEnvRecReadback AguaLEnvRecCi.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLEnvInstallValue.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord checker_erec_protected_calls.

Definition installedGroup before index vk :=
  VG vk (headerAt before index) (valueAt before index).

Theorem install fuel index view ciKind code vk s values final :
  PoolSmall (heap s) ->
  decVK (Z.to_nat (U code)) = Some vk ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "install_value" [index;view;ciKind;code] s = Ok (values,final) ->
  exists newView groupBase, values = [newView;groupBase] /\
    ArrExt (active (heap s)) (active (heap final)) /\
    decVG (active (heap final)) (Z.to_nat (U groupBase)) = Some (installedGroup (heap s) index vk).
Proof.
  intros Small VK Run.
  destruct (AguaLInstallValueEntry.execution AguaCheckerSourceProgram fuel "install_value" "erec_ci"
    "install_header" "install_value_guards" "env_push" "erec_vg" index view ciKind code s values final
    checker_install_value_lookup Run)
    as (k & ciValues & first & headerValues & second & guarded & pushValues & fourth &
        groupValues & fifth & Fuel & CI & Header & Guard & Push & Group & Values & Final).
  destruct (AguaLEnvRecCi.invocation AguaCheckerSourceProgram k "erec_ci" "erec_alloc" "dlp_copy"
    index ciKind (AguaLInstallValueEntry.entry s index view ciKind code) ciValues first Small
    checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup CI)
    as (ptr & Result & Top & Ext & CvRead & Val).
  pose proof (checker_install_header_erec_preserved _ _ _ _ _ Header) as Hdr.
  pose proof (AguaLInstallValueGuard.frame checker_erec_protected_calls AguaCheckerSourceProgram
    k "install_value_guards" _ Normal guarded checker_erec_protected_closed
    checker_erec_protected_install_value_guards Guard) as Guarded.
  pose proof (checker_env_push_erec_preserved _ _ _ _ _ Push) as Pushed.
  cbn [setLocs setLoc heap] in Hdr,Guarded.
  assert (Frame : ErecPreserved (heap first) (heap fourth)).
  { eapply AguaLErecPreserved.trans; [exact Hdr|].
    eapply AguaLErecPreserved.trans; [exact Guarded|exact Pushed]. }
  assert (Active : active (heap fourth) = active (heap first)).
  { unfold active. rewrite (erec_words _ _ Frame), (erec_top _ _ Frame). reflexivity. }
  assert (Space : PoolSmall (heap (setLocs fourth [6%nat] pushValues))).
  { change (PoolSmall (heap fourth)). unfold PoolSmall.
    rewrite (erec_words _ _ Frame). eapply call_pool; [exact CI|exact Small]. }
  assert (Owned : U ptr + 8 <= U (readWord (heap fourth) (tier0 1) (W 129))).
  { rewrite (erec_top _ _ Frame), Top. lia. }
  rewrite Result in Group. cbn [hd] in Group.
  destruct (AguaLEnvRecReadback.invocation AguaCheckerSourceProgram k "erec_vg" "erec_alloc" ptr code
    (setLocs fourth [6%nat] pushValues) groupValues fifth Space checker_erec_vg_lookup
    checker_erec_alloc_lookup Owned Group) as (base & Returned & _ & More & Decode).
  cbn [setLocs setLoc heap] in More, Decode. rewrite Active in More, Decode.
  exists (hd (W 0) pushValues), base. rewrite Final. cbn [heap].
  split; [rewrite Values, Returned; reflexivity|]. split.
  - intros i w Read. apply More. apply Ext. exact Read.
  - apply Decode; [exact VK|exact CvRead|exact Val].
Qed.

End AguaLEnvInstallValue.
Print Assumptions AguaLEnvInstallValue.install.
