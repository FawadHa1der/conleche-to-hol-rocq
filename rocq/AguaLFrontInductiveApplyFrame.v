(** Parsing and validation retain permanent records, declaration rows and
    input bytes before the installer begins. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveFieldStoreFrame
 AguaLFrontParamPutRoom AguaLFrontInitialParams.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveFieldStoreFrame
 AguaLFrontParamPutRoom AguaLFrontInitialParams.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveApplyFrame.
Definition ApplyPrefixFrame m final:=WordStoreFrame[1;70;71;192]%nat m final.
Theorem apply_prefix_frame m parsed validated:
 WordStoreFrame[70;71]%nat m parsed->WordStoreFrame[1;71;192]%nat parsed validated->ApplyPrefixFrame m validated.
Proof.
 intros Parsed Validated;eapply word_store_trans.
 - eapply word_store_widen;[|exact Parsed];cbn;intuition.
 - eapply word_store_widen;[|exact Validated];cbn;intuition.
Qed.
Theorem apply_prefix_permanent m final:ApplyPrefixFrame m final->words final(tier0 68)=words m(tier0 68).
Proof. intro Frame;apply(word_store_arrays _ _ _ Frame);cbn[arr tier0 List.In];intuition discriminate. Qed.
Theorem apply_prefix_declarations m final:ApplyPrefixFrame m final->words final(tier0 67)=words m(tier0 67).
Proof. intro Frame;apply(word_store_arrays _ _ _ Frame);cbn[arr tier0 List.In];intuition discriminate. Qed.
Theorem apply_prefix_ready m final:ApplyPrefixFrame m final->ParamReady m->ParamReady final.
Proof. intros Frame Ready;eapply param_ready_array;[exact(apply_prefix_permanent _ _ Frame)|exact Ready]. Qed.
End AguaLFrontInductiveApplyFrame.
Print Assumptions AguaLFrontInductiveApplyFrame.apply_prefix_ready.
