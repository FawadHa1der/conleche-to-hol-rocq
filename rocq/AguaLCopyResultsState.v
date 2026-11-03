(** Preservation of the remaining result-copy invariant after a concrete
    stack-local store, including arbitrary repeated destination variables. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLCompileContext AguaLLocalTarget
  AguaLWordStorePrimitive AguaLResultsContract AguaLCopyResultsContract.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame AguaLCompileContext AguaLLocalTarget
  AguaLWordStorePrimitive AguaLResultsContract AguaLCopyResultsContract.
Set Implicit Arguments.
Module AguaLCopyResultsState.
Lemma nth_tail_word vs j : nth j (tl vs) (W 0)=nth (Datatypes.S j) vs (W 0).
Proof. destruct vs; [destruct j; reflexivity|reflexivity]. Qed.
Theorem copy_results_tail c l d t x xs vs i : CopyResultsPre c l d (x::xs) vs i ->
  WordStoreResult (oneReg RCX) d (addr d (localSlot x)) (hd (W 0) vs) t ->
  CopyResultsPre c (AguaL.setLoc l x (hd (W 0) vs)) t xs (tl vs) (i+1).
Proof.
  intros P Store; pose proof (word_store_frame Store) as F; constructor.
  - exact (copy_allocation P).
  - eapply result_store_locals; [exact (copy_allocation P)|exact (copy_locals P)|
      apply (copy_bounds P); now left|exact (copy_fit P)|exact Store].
  - intros y Y; apply (copy_bounds P); now right.
  - exact (copy_fit P).
  - intros j J; rewrite nth_tail_word; replace (i+1+j)%nat with (i+Datatypes.S j)%nat by lia.
    eapply resultAt_copy_frame; [apply (copy_values P); cbn [List.length]; lia|exact F|].
    intros Big b B; eapply (copy_separate P); [now left|cbn [List.length]; lia|exact Big|exact B].
  - intros y Y j J Big b B; rewrite (localSlot_frame _ F ltac:(unfold oneReg; discriminate)),
      (result_addr_frame c _ F ltac:(unfold oneReg; discriminate)).
    eapply (copy_separate P); [now right|cbn [List.length]; lia|exact Big|exact B].
Qed.
Lemma copy_frames_compose d mid t x xs : FullFrame (oneReg RCX) (region (addr d (localSlot x)) 8) d mid ->
  FullFrame (oneReg RCX) (copyResultMem mid xs) mid t -> FullFrame (oneReg RCX) (copyResultMem d (x::xs)) d t.
Proof.
  intros F G; eapply full_weaken; [| |eapply full_trans; [exact F|exact G]].
  - intros r [R|R]; exact R.
  - intros q [Q|[y [Y Q]]].
    + exists x; split; [now left|exact Q].
    + exists y; split; [now right|]. rewrite (localSlot_frame _ F ltac:(unfold oneReg; discriminate)) in Q; exact Q.
Qed.
Print Assumptions copy_results_tail.
End AguaLCopyResultsState.
