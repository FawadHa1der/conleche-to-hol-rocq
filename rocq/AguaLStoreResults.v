(** Complete exact storeRes recursion, copying actual ABI results back to
    the caller's finite locals. The theorem follows source setLocs order,
    so duplicate target names are handled without a uniqueness premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLLocalTarget AguaLWordStorePrimitive AguaLStoreResultStep
  AguaLCopyResultsContract AguaLCopyResultsState.
Import ListNotations X64Words X64 X64Memory X64Hoare X64RegFrame X64FullFrame
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLLocalTarget AguaLWordStorePrimitive AguaLStoreResultStep
  AguaLCopyResultsContract AguaLCopyResultsState.
Set Implicit Arguments.
Module AguaLStoreResults.
Theorem storeRes_correct xs : forall c l d vs i,CopyResultsPre c l d xs vs i ->
  Triple (storeRes (tab c) xs i) (fun t=>t=d) (fun t=>CopyResultsResult c l d xs vs t).
Proof.
  induction xs as [|x xs IH]; intros c l d vs i P.
  - cbn [storeRes]; eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; constructor; [apply full_refl|exact (copy_locals P)].
  - rewrite storeRes_factor; eapply triple_bind with (Q:=fun t=>WordStoreResult (oneReg RCX) d (addr d (localSlot x)) (hd (W 0) vs) t).
    + apply storeResultOne_correct.
      * pose proof (copy_values P (j:=0) ltac:(cbn [List.length]; lia)) as Value.
        rewrite Nat.add_0_r in Value; destruct vs; exact Value.
      * eapply copy_local_owned; [exact (copy_allocation P)|exact (copy_locals P)|apply (copy_bounds P); now left].
    + intros ds Store; eapply triple_weaken; [intros t Eq; exact Eq| |apply IH; eapply copy_results_tail; [exact P|exact Store]].
      intros t Rest; constructor.
      * eapply copy_frames_compose; [exact (word_store_frame Store)|exact (copied_frame Rest)].
      * exact (copied_locals Rest).
Qed.
Print Assumptions storeRes_correct.
End AguaLStoreResults.
