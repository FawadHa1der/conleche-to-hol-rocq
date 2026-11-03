(** Owned source/destination contract for stack-passed parameters. The
    separation requirement is bytewise, so fixed-width address aliasing is
    not silently assumed away. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLWordStorePrimitive AguaLCopyResultsContract AguaLCopyParameterStep.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLWordStorePrimitive AguaLCopyResultsContract AguaLCopyParameterStep.
Set Implicit Arguments.
Module AguaLCopyParametersContract.
Record CopyParamsPre c l d i vs : Prop := {
  cp_allocation : allocation c=[];
  cp_locals : LocalsAt c l d;
  cp_bound : (i+length vs<=localsCount c)%nat;
  cp_fit : (8*Z.of_nat (localsCount c)<=wordModulus)%Z;
  cp_values : forall j v,nth_error vs j=Some v -> load 8 (dmem d) (paramAddr d (i+j))=Some (U v);
  cp_separate : forall x, In x (seq i (length vs)) -> forall j,(j<length vs)%nat ->
    forall b,(b<8)%nat -> ~region (addr d (localSlot x)) 8 (offset (paramAddr d (i+j)) b)
}.
Record CopyParamsResult c l d i vs t : Prop := {
  cp_frame : FullFrame (oneReg RAX) (copyResultMem d (seq i (length vs))) d t;
  cp_final_locals : LocalsAt c (AguaL.setLocs l (seq i (length vs)) vs) t
}.
Theorem copy_params_tail c l d t i v vs : CopyParamsPre c l d i (v::vs) ->
  WordStoreResult (oneReg RAX) d (addr d (localSlot i)) v t ->
  CopyParamsPre c (AguaL.setLoc l i v) t (i+1) vs.
Proof.
  intros P Store; pose proof (word_store_frame Store) as F; constructor.
  - exact (cp_allocation P).
  - eapply copyParam_locals; [exact (cp_allocation P)|exact (cp_locals P)|
      pose proof (cp_bound P); cbn [length] in H; lia|exact (cp_fit P)|exact Store].
  - pose proof (cp_bound P); cbn [length] in H; lia.
  - exact (cp_fit P).
  - intros j w V; rewrite (@paramAddr_frame d t (oneReg RAX) _ (i+1+j) F ltac:(unfold oneReg; discriminate)).
    replace (load 8 (dmem t) (paramAddr d (i+1+j))) with (load 8 (dmem d) (paramAddr d (i+1+j))).
    + replace (i+1+j)%nat with (i+Datatypes.S j)%nat by lia; apply (cp_values P); exact V.
    + symmetry; apply load_ext; intros b B; apply (full_memory F).
      replace (i+1+j)%nat with (i+Datatypes.S j)%nat by lia.
      apply (cp_separate P (x:=i)); [cbn [length seq]; now left|apply nth_error_Some; cbn [nth_error]; rewrite V; discriminate|exact B].
  - intros x X j J b B; rewrite (@localSlot_frame d t (oneReg RAX) _ x F ltac:(unfold oneReg; discriminate)),
      (@paramAddr_frame d t (oneReg RAX) _ (i+1+j) F ltac:(unfold oneReg; discriminate)).
    replace (i+1+j)%nat with (i+Datatypes.S j)%nat by lia; apply (cp_separate P (x:=x)).
    + apply in_seq in X; apply in_seq; cbn [length]; lia.
    + cbn [length]; lia.
    + exact B.
Qed.
Lemma copy_param_frames d mid t i xs : FullFrame (oneReg RAX) (region (addr d (localSlot i)) 8) d mid ->
  FullFrame (oneReg RAX) (copyResultMem mid xs) mid t ->
  FullFrame (oneReg RAX) (copyResultMem d (i::xs)) d t.
Proof.
  intros F G; eapply full_weaken; [| |eapply full_trans; [exact F|exact G]].
  - intros r [R|R]; exact R.
  - intros q [Q|[y [Y Q]]].
    + exists i; split; [now left|exact Q].
    + exists y; split; [now right|]. rewrite (@localSlot_frame d mid (oneReg RAX) _ y F ltac:(unfold oneReg; discriminate)) in Q; exact Q.
Qed.
End AguaLCopyParametersContract.
