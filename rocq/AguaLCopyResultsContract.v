(** Finite caller-local and result-buffer invariant for storeRes. Duplicate
    destination locals are allowed: successive copies follow setLocs order. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompileContext AguaLLocalTarget AguaLLocalArithmetic AguaLAllocationFacts AguaLLocalState
  AguaLWordStorePrimitive AguaLResultRegisters AguaLResultsContract AguaLStoreResultStep.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaLCompileContext AguaLLocalTarget AguaLLocalArithmetic AguaLAllocationFacts AguaLLocalState
  AguaLWordStorePrimitive AguaLResultRegisters AguaLResultsContract AguaLStoreResultStep.
Set Implicit Arguments.
Module AguaLCopyResultsContract.
Definition copyResultMem d xs q := exists x,In x xs /\ region (addr d (localSlot x)) 8 q.
Definition CopySeparated c d xs i n := forall x,In x xs -> forall j,(i<=j<i+n)%nat -> (maxRes<=j)%nat ->
  forall b,(b<8)%nat -> ~region (addr d (localSlot x)) 8 (offset (resultAddr c d j) b).
Record CopyResultsPre c l d xs vs i : Prop := {
  copy_allocation : allocation c=[];
  copy_locals : LocalsAt c l d;
  copy_bounds : forall x,In x xs -> (x<localsCount c)%nat;
  copy_fit : (8*Z.of_nat (localsCount c)<=wordModulus)%Z;
  copy_values : forall j,(j<List.length xs)%nat -> ResultAt c d (i+j) (nth j vs (W 0));
  copy_separate : CopySeparated c d xs i (List.length xs)
}.
Record CopyResultsResult c l d xs vs t : Prop := {
  copied_frame : FullFrame (oneReg RCX) (copyResultMem d xs) d t;
  copied_locals : LocalsAt c (AguaL.setLocs l xs vs) t
}.
Lemma empty_allocation_good c : allocation c=[] -> AllocationGood c.
Proof. intro Empty; constructor; [rewrite Empty; constructor|intros x r Alloc; rewrite Empty in Alloc; discriminate]. Qed.
Lemma copy_local_owned c l d x : allocation c=[] -> LocalsAt c l d -> (x<localsCount c)%nat ->
  exists old,load 8 (dmem d) (addr d (localSlot x))=Some old.
Proof.
  intros Empty Locals X; specialize (Locals x X); unfold localValue,localRM in Locals; rewrite Empty in Locals; cbn [lookupAlloc] in Locals.
  exists (U (AguaL.locals l x)); apply operand_word_read,Locals.
Qed.
Lemma localSlot_frame d t A B x : FullFrame A B d t -> ~A RSP -> addr t (localSlot x)=addr d (localSlot x).
Proof.
  intros F SP; unfold localSlot,AguaLCompilerLeaf.AguaLCompilerLeaf.slot,addr; cbn [base index displacement]; rewrite (full_regs F RSP SP); reflexivity.
Qed.
Lemma resultAt_copy_frame c d t x j v : ResultAt c d j v -> FullFrame (oneReg RCX) (region (addr d (localSlot x)) 8) d t ->
  ((maxRes<=j)%nat -> forall b,(b<8)%nat -> ~region (addr d (localSlot x)) 8 (offset (resultAddr c d j) b)) -> ResultAt c t j v.
Proof.
  intros Value F Separate; unfold ResultAt in *; destruct (j<?maxRes)%nat eqn:Small.
  - rewrite (full_regs F (resReg j)); [exact Value|unfold oneReg; exact (proj1 (proj2 (proj2 (proj2 (resReg_reserved j)))))].
  - apply Nat.ltb_ge in Small; rewrite (result_addr_frame c _ F ltac:(unfold oneReg; discriminate)).
    replace (load 8 (dmem t) (resultAddr c d j)) with (load 8 (dmem d) (resultAddr c d j)); [exact Value|].
    symmetry; apply load_ext; intros b B; apply (full_memory F),Separate; assumption.
Qed.
Lemma result_store_locals c l d t x v : allocation c=[] -> LocalsAt c l d -> (x<localsCount c)%nat ->
  (8*Z.of_nat (localsCount c)<=wordModulus)%Z -> WordStoreResult (oneReg RCX) d (addr d (localSlot x)) v t ->
  LocalsAt c (AguaL.setLoc l x v) t.
Proof.
  intros Empty Locals X Fit Store; eapply locals_after_assignment with (e:=AguaL.Const (W 0));
    [apply empty_allocation_good,Empty|exact Locals|exact X| |apply result_store_assignment; [exact Empty|exact Store]].
  cbn [AguaLTemps.AguaLTemps.tempsE]; rewrite Nat.add_0_r; exact Fit.
Qed.
Print Assumptions result_store_locals.
End AguaLCopyResultsContract.
