(** Read the actual pending target after push and scratch cleanup.
    In the direct case the decoded group is the installed one itself. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLEnvRec AguaLEnvInstallValue
  AguaLEnvPromoteVg AguaLEnvPromoteBounds AguaLPendingDecode AguaLPendingPromoted
  AguaLPendingInstalled AguaLPendingSuffix AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLEnvInstallValue
  AguaLEnvPromoteVg AguaLEnvPromoteBounds AguaLPendingDecode AguaLPendingPromoted
  AguaLPendingInstalled AguaLPendingSuffix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPromotionBounds.
Local Opaque AguaCheckerSourceProgram exec invoke W U decVG.

Theorem direct i v next src initial final dst old :
  Promotion i v next src initial final dst old ->
  Persistent old ->
  decVG (erecP final) (Z.to_nat (U dst)) = Some old.
Proof.
  intros (fuel & before & pointers & promoted & pushed & c & x & ws & Input & Pool &
          _ & _ & _ & _ & Words & _ & _ & Decode) Direct.
  rewrite <- Pool in Input.
  destruct (direct_fits _ _ _ _ _ _ _ Input Words Direct) as [Fit Same].
  specialize (Decode Fit). unfold group in Decode. rewrite Same in Decode. exact Decode.
Qed.

Theorem split_target i v next src initial final dst old :
  Promotion i v next src initial final dst old ->
  exists fuel before pointers promoted c x ws,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "promote_vg" [src;next] before = Ok (pointers,promoted) /\
    dst = hd (W 0) pointers /\ ReturnedWords fuel src (heap before) old c x ws /\
    ((Fits c x ws /\ decVG (erecP final) (Z.to_nat (U dst)) = Some (group old c x ws)) \/
      Violation fuel src (heap before) old c x ws).
Proof.
  intros (fuel & before & pointers & promoted & pushed & c & x & ws & Input & Pool &
          Promote & Dst & _ & _ & Words & _ & _ & Decode).
  rewrite <- Pool in Input.
  exists fuel,before,pointers,promoted,c,x,ws.
  split; [exact Promote|]. split; [exact Dst|]. split; [exact Words|].
  destruct (resolution _ _ _ _ _ _ _ Input Words) as [Fit|Fault].
  - left. exact (conj Fit (Decode Fit)).
  - right. exact Fault.
Qed.

Theorem raised_direct prepared i v mid g vk c x ws :
  Raised prepared i v mid g vk c x ws ->
  Persistent (installedGroup prepared (W (Z.of_nat i)) vk) ->
  Fits c x ws /\ installed prepared i vk c x ws = installedGroup prepared (W (Z.of_nat i)) vk /\
  decVG (erecP mid) (Z.to_nat (U g)) = Some (installedGroup prepared (W (Z.of_nat i)) vk).
Proof.
  intros (ci & code & fuel & src & next & before & pointers & promoted & pushed &
          _ & Input & _ & _ & _ & Words & Decode) Direct.
  destruct (direct_fits _ _ _ _ _ _ _ Input Words Direct) as [Fit Same].
  split; [exact Fit|]. split; [exact Same|].
  specialize (Decode Fit). unfold installed, group in Decode. rewrite Same in Decode. exact Decode.
Qed.

End AguaLPendingPromotionBounds.
Print Assumptions AguaLPendingPromotionBounds.raised_direct.
