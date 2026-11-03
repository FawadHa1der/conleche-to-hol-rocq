(** Complete post-call result transfer: store the available declared results
    and zero any remaining caller destinations. The final finite locals are
    exactly source setLocs, including duplicate names and absent values. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLLocalTarget
  AguaLCopyResultsContract AguaLStoreResults AguaLZeroLocals.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLLocalTarget
  AguaLCopyResultsContract AguaLStoreResults AguaLZeroLocals.
Set Implicit Arguments.
Module AguaLCallResults.
Lemma setLocs_app l xs ys vs : AguaL.setLocs l (xs++ys) vs=AguaL.setLocs (AguaL.setLocs l xs vs) ys (skipn (List.length xs) vs).
Proof.
  revert l vs; induction xs as [|x xs IH]; intros l vs; cbn [List.app List.length AguaL.setLocs]; [reflexivity|].
  rewrite IH; destruct vs; cbn [tl skipn]; rewrite ?skipn_nil; reflexivity.
Qed.
Lemma setLocs_transfer l xs vs n : (List.length vs<=n)%nat ->
  AguaL.setLocs (AguaL.setLocs l (firstn n xs) vs) (skipn n xs) []=AguaL.setLocs l xs vs.
Proof.
  intro Bound; destruct (Nat.le_ge_cases n (List.length xs)) as [Enough|Short].
  - pose proof (@setLocs_app l (firstn n xs) (skipn n xs) vs) as Eq.
    rewrite firstn_skipn,firstn_length_le in Eq by exact Enough.
    rewrite (@skipn_all2 word n vs Bound) in Eq; symmetry; exact Eq.
  - assert (N : (List.length xs<=n)%nat) by lia; rewrite firstn_all2,skipn_all2 by exact N; reflexivity.
Qed.
Definition transferResults c xs n := storeRes (tab c) (firstn n xs) 0++zeroVars (skipn n xs).
Definition CallResultsPre c l d xs vs n := CopyResultsPre c l d (firstn n xs) vs 0 /\
  (forall x,In x xs -> (x<localsCount c)%nat) /\ (List.length vs<=n)%nat.
Theorem transferResults_correct c l d xs vs n : CallResultsPre c l d xs vs n ->
  Triple (transferResults c xs n) (fun t=>t=d) (fun t=>CopyResultsResult c l d xs vs t).
Proof.
  intros [P [Bounds Count]]; unfold transferResults; eapply triple_bind; [apply storeRes_correct,P|].
  intros ds Stored; eapply triple_weaken; [intros t Eq; exact Eq| |apply zeroVars_correct; constructor].
  - intros t Zeroed; constructor.
    + eapply full_weaken; [| |eapply full_trans; [exact (copied_frame Stored)|exact (copied_frame Zeroed)]].
      * intros r [R|R]; exact R.
      * intros q [[x [X R]]|[x [X R]]]; exists x; split.
        -- rewrite <-(firstn_skipn n xs); apply in_or_app; left; exact X.
        -- exact R.
        -- rewrite <-(firstn_skipn n xs); apply in_or_app; right; exact X.
        -- rewrite (localSlot_frame _ (copied_frame Stored) ltac:(unfold oneReg; discriminate)) in R; exact R.
    + rewrite <-(@setLocs_transfer l xs vs n Count); exact (copied_locals Zeroed).
  - exact (copy_allocation P).
  - exact (copied_locals Stored).
  - intros x X; apply Bounds; rewrite <-(firstn_skipn n xs); apply in_or_app; right; exact X.
  - exact (copy_fit P).
Qed.
Print Assumptions transferResults_correct.
End AguaLCallResults.
