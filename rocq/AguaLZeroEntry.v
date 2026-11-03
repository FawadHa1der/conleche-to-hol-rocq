(** All selected local-zero instructions, with precise register and stack
    effects and preservation of the complete finite local representation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLGenContract AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLAllocationFacts
  AguaLDefAssign AguaLFunctionEntry AguaLZeroEntryStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLGenContract AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLDefAssign AguaLFunctionEntry AguaLZeroEntryStep.
Set Implicit Arguments.
Module AguaLZeroEntry.
Definition zeroList c xs := flat_map (fun x=>[zeroLocal c x]) xs.
Definition zeroTargets need j n := filter (fun x=>contains x need) (seq j n).
Definition localSetRegs c xs r := exists x, In x xs /\ localRegisters c x r.
Definition localSetMem c d xs q := exists x, In x xs /\ localRegion c x d q.
Lemma zeroLocals_list c need j n : zeroLocals c need j n=zeroList c (zeroTargets need j n).
Proof.
  revert j; induction n as [|n IH]; intro j; [reflexivity|].
  cbn [zeroLocals zeroTargets seq filter]; destruct (contains j need); cbn [zeroList flat_map];
    replace (j+1)%nat with (Datatypes.S j) by lia; rewrite IH; reflexivity.
Qed.
Lemma targets_spec need j n x : In x (zeroTargets need j n) <-> In x need /\ (j<=x<j+n)%nat.
Proof. unfold zeroTargets; rewrite filter_In,contains_spec,in_seq; tauto. Qed.
Lemma localRegion_sp c x d t : regs t RSP=regs d RSP -> localRegion c x t=localRegion c x d.
Proof.
  intro SP; unfold localRegion; destruct (lookupAlloc x (allocation c)); [reflexivity|].
  rewrite !local_slot_offset,SP; reflexivity.
Qed.
Lemma local_frames_compose c d mid t x xs : AllocationGood c ->
  FullFrame (localRegisters c x) (localRegion c x d) d mid ->
  FullFrame (localSetRegs c xs) (localSetMem c mid xs) mid t ->
  FullFrame (localSetRegs c (x::xs)) (localSetMem c d (x::xs)) d t.
Proof.
  intros Good F G; eapply full_weaken; [| |eapply full_trans; [exact F|exact G]].
  - intros r [R|[y [Y R]]]; [exists x; split; [now left|exact R]|exists y; split; [now right|exact R]].
  - intros q [Q|[y [Y Q]]].
    + exists x; split; [now left|exact Q].
    + exists y; split; [now right|]. rewrite (@localRegion_sp c y d mid (full_regs F RSP (@local_stack_free c x Good))) in Q; exact Q.
Qed.
Record ZeroListResult c l d xs t : Prop := {
  zero_list_frame : FullFrame (localSetRegs c xs) (localSetMem c d xs) d t;
  zero_list_locals : LocalsAt c (AguaL.setLocs l xs []) t
}.
Theorem zeroList_correct xs : forall c l d, AllocationGood c -> LocalsAt c l d ->
  (forall x, In x xs -> (x<localsCount c)%nat) -> (8*Z.of_nat (localsCount c)<=wordModulus)%Z ->
  Triple (zeroList c xs) (fun t=>t=d) (fun t=>ZeroListResult c l d xs t).
Proof.
  induction xs as [|x xs IH]; intros c l d Good Locals Bound Fit.
  - cbn [zeroList flat_map]; eapply triple_weaken with (Q:=fun t=>t=d); [intros t E; exact E| |apply triple_nil].
    intros t ->; constructor; [apply full_refl|exact Locals].
  - change (Triple ([zeroLocal c x]++zeroList c xs) (fun t=>t=d) (fun t=>ZeroListResult c l d (x::xs) t)).
    eapply triple_bind; [apply zeroLocal_locals; [exact Good|exact Locals|apply Bound; now left|exact Fit]|].
    intros ds [Store Next]; eapply triple_weaken; [intros t E; exact E| |apply IH; [exact Good|exact Next| |exact Fit]].
    + intros t Rest; constructor; [eapply local_frames_compose; [exact Good|exact (local_store_frame Store)|exact (zero_list_frame Rest)]|exact (zero_list_locals Rest)].
    + intros y Y; apply Bound; now right.
Qed.
Theorem zeroLocals_correct c need j n l d : AllocationGood c -> LocalsAt c l d ->
  (j+n<=localsCount c)%nat -> (8*Z.of_nat (localsCount c)<=wordModulus)%Z ->
  Triple (zeroLocals c need j n) (fun t=>t=d)
    (fun t=>ZeroListResult c l d (zeroTargets need j n) t).
Proof.
  intros Good Locals Bound Fit; rewrite zeroLocals_list; apply zeroList_correct; try assumption.
  intros x X; apply targets_spec in X; lia.
Qed.
Print Assumptions zeroLocals_correct.
End AguaLZeroEntry.
