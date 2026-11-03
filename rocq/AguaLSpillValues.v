(** The actual spill prefix retains both the next expression's invariant
    and the concrete saved source value. The spill is separated from the
    recursive child's temporary interval by the proved stack allocator. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership
  X64Layout X64Hoare X64Ownership X64Frames AguaL AguaLCompilerLeaf AguaLCompilerCompose
  AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLExprFacts AguaLExprContract AguaLExprCorrect.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64MemoryOwnership
  X64Layout X64Hoare X64Ownership X64Frames AguaLCompilerLeaf AguaLCompilerCompose
  AguaLTemps AguaLCompileExpr AguaLArithmetic AguaLExprFacts AguaLExprContract AguaLExprCorrect.
Set Implicit Arguments.
Module AguaLSpillValues.
Record SpillValue ctx w l root b k budget d value t : Prop := {
  spill_pre : Pre ctx w l t b (k+1) budget;
  spill_frame : Frame (footprint ctx d root k) d t;
  spill_load : load 8 (dmem t) (addr t (tmp ctx k))=Some (U value)
}.
Theorem spill_prefix_value ctx w l root a b k budget d value :
  AguaL.evalE a l=AguaL.Ok value -> Pre ctx w l d root k budget ->
  tempsE root=Nat.max (tempsE a) (1+tempsE b) ->
  Facts ctx w l d a -> Facts ctx w l d b ->
  Safe ctx w l d a (footprint ctx d root k) -> Safe ctx w l d b (footprint ctx d root k) ->
  Layouts ctx a -> Layouts ctx b ->
  Triple (compileE ctx a k++[movMR (tmp ctx k) RAX]) (fun t=>t=d)
    (fun t=>SpillValue ctx w l root b k budget d value t).
Proof.
  intros EA P Temp FA FB SA SB LA LB.
  assert (ACount : (tempsE a<=tempsE root)%nat) by (rewrite Temp; apply Nat.le_max_l).
  assert (BCount : (1+tempsE b<=tempsE root)%nat) by (rewrite Temp; apply Nat.le_max_r).
  assert (PA : Pre ctx w l d a k budget).
  { eapply pre_initial_child; [exact P|lia|lia|exact FA|exact SA|exact LA]. }
  pose proof (@compileE_correct ctx w l a k budget d value EA PA) as A.
  pose proof (@triple_keeps _ _ _ d eq_refl A) as AK.
  intros p h pos t K Code Same N; subst t.
  eapply AK; [eapply segment_app_left; exact Code|reflexivity|].
  intros da [VA KA].
  assert (RootA : Frame (footprint ctx d root k) d da).
  { eapply frame_weaken with (A:=footprint ctx d a k); [unfold footprint; apply temp_mono; lia|exact (value_frame VA)]. }
  assert (Addr : addr da (tmp ctx k)=tmpAddr (regs d RSP) (localCount ctx) k).
  { unfold tmp; rewrite (slot_rsp_frame _ (value_frame VA)),tmpAddr_slot; reflexivity. }
  assert (Owned : exists old,load 8 (dmem da) (addr da (tmp ctx k))=Some old).
  { rewrite Addr; eapply reserves_keeps; [exact (pre_reserve P)|exact KA|]. pose proof (pre_bound P); lia. }
  destruct Owned as [old Owned].
  eapply ev_movMR; [eapply segment_instruction; eapply segment_app_right; exact Code|exact Owned|].
  set (ds:=setMem da (store 8 (dmem da) (addr da (tmp ctx k)) (U (regs da RAX)))).
  assert (FS : Frame (footprint ctx d root k) d ds).
  { eapply frame_weaken; [|eapply frame_trans; [exact RootA|unfold ds; apply frame_store]].
    unfold union; intros q [Q|Q]; [exact Q|]. rewrite Addr in Q; apply temp_one in Q.
    unfold footprint; eapply temp_mono; [| |exact Q]; lia. }
  assert (KS : Keeps d ds) by (eapply keeps_trans; [exact KA|unfold ds; apply store_ownership]).
  assert (PB : Pre ctx w l ds b (k+1) budget).
  { eapply pre_child; [exact P|lia|lia|exact FB|exact SB|exact LB|exact FS|exact KS]. }
  assert (PV : SpillValue ctx w l root b k budget d value ds).
  { constructor; [exact PB|exact FS|]. unfold ds; cbn [dmem setMem].
    change (load 8 (store 8 (dmem da) (addr da (tmp ctx k)) (U (regs da RAX))) (addr da (tmp ctx k))=Some (U value)).
    rewrite load_store_word,(value_rax VA); reflexivity. }
  specialize (N ds PV); rewrite List.length_app in N; cbn [List.length] in N.
  replace (pos+(List.length (compileE ctx a k)+1))%nat with (Datatypes.S (pos+List.length (compileE ctx a k))) in N by lia; exact N.
Qed.
Print Assumptions spill_prefix_value.
End AguaLSpillValues.
