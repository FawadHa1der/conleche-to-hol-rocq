(** Complete actual stack-parameter copying loop, with source-memory
    separation, all local values, and precise concrete effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLWordStorePrimitive
  AguaLCopyResultsContract AguaLFunctionEntry AguaLCopyParameterStep AguaLCopyParametersContract.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext AguaLLocalTarget
  AguaLWordStorePrimitive AguaLCopyResultsContract AguaLFunctionEntry AguaLCopyParameterStep AguaLCopyParametersContract.
Set Implicit Arguments.
Module AguaLCopyParameters.
Theorem copyParams_correct vs : forall c l d i,CopyParamsPre c l d i vs ->
  Triple (copyParams i (length vs)) (fun t=>t=d) (fun t=>CopyParamsResult c l d i vs t).
Proof.
  induction vs as [|v vs IH]; intros c l d i P.
  - cbn [length copyParams]; eapply triple_weaken with (Q:=fun t=>t=d); [intros t E; exact E| |apply triple_nil].
    intros t ->; constructor; [apply full_refl|exact (cp_locals P)].
  - change (Triple (copyParam i++copyParams (i+1) (length vs)) (fun t=>t=d) (fun t=>CopyParamsResult c l d i (v::vs) t)).
    eapply triple_bind with (Q:=fun t=>WordStoreResult (oneReg RAX) d (addr d (localSlot i)) v t).
    + apply copyParam_correct.
      * replace i with (i+0)%nat at 1 by lia; apply (cp_values P); reflexivity.
      * eapply copy_local_owned; [exact (cp_allocation P)|exact (cp_locals P)|].
        pose proof (cp_bound P); cbn [length] in H; lia.
    + intros ds Store; eapply triple_weaken; [intros t E; exact E| |apply IH; eapply copy_params_tail; [exact P|exact Store]].
      intros t Rest; constructor.
      * cbn [length seq]; replace (Datatypes.S i) with (i+1)%nat by lia.
        eapply copy_param_frames; [exact (word_store_frame Store)|exact (cp_frame Rest)].
      * cbn [length seq AguaL.setLocs hd tl]; replace (Datatypes.S i) with (i+1)%nat by lia; exact (cp_final_locals Rest).
Qed.
Print Assumptions copyParams_correct.
End AguaLCopyParameters.
