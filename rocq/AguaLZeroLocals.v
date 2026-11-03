(** Exact zeroVars recursion for caller destinations beyond the callee's
    declared result count. Every zero is a concrete eight-byte stack store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64Hoare X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLLocalTarget AguaLLocalState AguaLWordStorePrimitive
  AguaLCopyResultsContract AguaLCopyResultsState.
Import ListNotations X64Words X64 X64Memory X64Hoare X64RegFrame X64FullFrame
  AguaLGenContract AguaLCompileContext AguaLCompileValues AguaLLocalTarget AguaLLocalState AguaLWordStorePrimitive
  AguaLCopyResultsContract AguaLCopyResultsState.
Set Implicit Arguments.
Module AguaLZeroLocals.
Record ZeroLocalsPre c l d xs : Prop := {
  zero_allocation : allocation c=[];
  zero_locals : LocalsAt c l d;
  zero_bounds : forall x,In x xs -> (x<localsCount c)%nat;
  zero_fit : (8*Z.of_nat (localsCount c)<=wordModulus)%Z
}.
Theorem zeroVars_correct xs : forall c l d,ZeroLocalsPre c l d xs ->
  Triple (zeroVars xs) (fun t=>t=d) (fun t=>CopyResultsResult c l d xs [] t).
Proof.
  induction xs as [|x xs IH]; intros c l d P.
  - cbn [zeroVars]; eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; constructor; [apply full_refl|exact (zero_locals P)].
  - change (Triple ([X64Parse.X64Parse.Instruction (Mov64 (Mem (localSlot x)) (Imm 0))]++zeroVars xs) (fun t=>t=d)
      (fun t=>CopyResultsResult c l d (x::xs) [] t)).
    eapply triple_bind with (Q:=fun t=>WordStoreResult (oneReg RCX) d (addr d (localSlot x)) (W 0) t).
    + eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store with (value:=W 0); [reflexivity|reflexivity|]].
      * intros t Store; eapply word_store_weaken with (A:=fun _=>False); [intros r Impossible; contradiction|exact Store].
      * eapply copy_local_owned; [exact (zero_allocation P)|exact (zero_locals P)|apply (zero_bounds P); now left].
    + intros ds Store; eapply triple_weaken; [intros t Eq; exact Eq| |apply IH; constructor].
      * intros t Rest; constructor; [eapply copy_frames_compose; [exact (word_store_frame Store)|exact (copied_frame Rest)]|exact (copied_locals Rest)].
      * exact (zero_allocation P).
      * eapply result_store_locals; [exact (zero_allocation P)|exact (zero_locals P)|
          apply (zero_bounds P); now left|exact (zero_fit P)|exact Store].
      * intros y Y; apply (zero_bounds P); now right.
      * exact (zero_fit P).
Qed.
Print Assumptions zeroVars_correct.
End AguaLZeroLocals.
