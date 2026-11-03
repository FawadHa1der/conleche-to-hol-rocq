(** Actual evaluation and store of one stack argument. Ownership and the
    invariant for all remaining arguments are derived from the machine frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership X64Layout X64Hoare X64Ownership X64Frames
  AguaL AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr AguaLArithmetic
  AguaLExprContract AguaLExprCorrect AguaLArgsContract.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership X64Layout X64Hoare X64Ownership X64Frames
  AguaLCompilerLeaf AguaLCompilerCompose AguaLTemps AguaLCompileExpr AguaLArithmetic
  AguaLExprContract AguaLExprCorrect AguaLArgsContract.
Set Implicit Arguments.
Module AguaLArgsSpill.
Record ArgsSpill ctx w l d i e es budget value t : Prop := {
  argument_tail : ArgsPre ctx w l t (i+1) es budget;
  argument_frame : Frame (argsRegion ctx d i (e::es)) d t;
  argument_load : load 8 (dmem t) (addr t (tmp ctx i))=Some (U value)
}.
Theorem argument_spill_correct ctx w l d i e es budget value :
  AguaL.evalE e l=AguaL.Ok value -> ArgsPre ctx w l d i (e::es) budget ->
  Triple (compileE ctx e i++[movMR (tmp ctx i) RAX]) (fun t=>t=d)
    (fun t=>ArgsSpill ctx w l d i e es budget value t).
Proof.
  intros Eval P; pose proof (@compileE_correct ctx w l e i budget d value Eval (args_pre_head P)) as A.
  pose proof (@triple_keeps _ _ _ d eq_refl A) as AK.
  intros p h pos t K Code Same N; subst t.
  eapply AK; [eapply segment_app_left; exact Code|reflexivity|].
  intros da [VA KA].
  assert (RootA : Frame (argsRegion ctx d i (e::es)) d da).
  { eapply frame_weaken; [apply args_region_head|exact (value_frame VA)]. }
  assert (Addr : addr da (tmp ctx i)=tmpAddr (regs d RSP) (localCount ctx) i).
  { unfold tmp; rewrite (slot_rsp_frame _ (value_frame VA)),tmpAddr_slot; reflexivity. }
  assert (Owned : exists old,load 8 (dmem da) (addr da (tmp ctx i))=Some old).
  { rewrite Addr; eapply reserves_keeps; [exact (args_reserve P)|exact KA|].
    pose proof (args_bound P); cbn [tempsArgs] in H; lia. }
  destruct Owned as [old Owned].
  eapply ev_movMR; [eapply segment_instruction; eapply segment_app_right; exact Code|exact Owned|].
  set (ds:=setMem da (store 8 (dmem da) (addr da (tmp ctx i)) (U (regs da RAX)))).
  assert (FS : Frame (argsRegion ctx d i (e::es)) d ds).
  { eapply frame_weaken; [|eapply frame_trans; [exact RootA|unfold ds; apply frame_store]].
    unfold union; intros q [Q|Q]; [exact Q|]. rewrite Addr in Q; apply args_region_slot,Q. }
  assert (KS : Keeps d ds) by (eapply keeps_trans; [exact KA|unfold ds; apply store_ownership]).
  assert (PV : ArgsSpill ctx w l d i e es budget value ds).
  { constructor; [eapply args_pre_tail; [exact P|exact FS|exact KS]|exact FS|].
    unfold ds; cbn [dmem setMem].
    change (load 8 (store 8 (dmem da) (addr da (tmp ctx i)) (U (regs da RAX))) (addr da (tmp ctx i))=Some (U value)).
    rewrite load_store_word,(value_rax VA); reflexivity. }
  specialize (N ds PV); rewrite List.length_app in N; cbn [List.length] in N.
  replace (pos+(List.length (compileE ctx e i)+1))%nat with (Datatypes.S (pos+List.length (compileE ctx e i))) in N by lia; exact N.
Qed.
Print Assumptions argument_spill_correct.
End AguaLArgsSpill.
