(** From the literal step between target_rec_pins and class_rec_tys_ok:
    all pre-existing IW words are preserved. The only direct writes are to
    the newly allocated fourteen-word record, including its last two fields
    after class_gen_prefix_binders returns. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare
  AguaLPendingIwRecRecord AguaLPendingIwRecDrivers.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare AguaLPendingIwRecRecord AguaLPendingIwRecDrivers.
Module AguaLPendingIwRecMiddle.

Definition initial := firstn 10 middleCode.
Definition writes := skipn 11 middleCode.

Lemma cut :
  append_code middleCode Skip = append_code initial
    (Seq (Call [29%nat] "iw_alloc" [Const (W 14)]) (append_code writes Skip)).
Proof. reflexivity. Qed.

Lemma initial_frame : frame 0 (append_code initial Skip) = true.
Proof. reflexivity. Qed.

Lemma safe : fits allowed (append_code initial Skip) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma checked_writes : Forall (Field 29%nat 14) writes.
Proof.
  cbn [writes middleCode skipn].
  constructor. { right. left. exists (Ld64 200%nat (Binary BAdd (Var 1%nat) (Const (W 4)))). reflexivity. }
  constructor. { right. right. exists 1, (Var 3%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 2, (Var 4%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 3, (Var 21%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 4, (Var 22%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 5, (Var 26%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 6, (Var 27%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 7, (Ld64 200%nat (Var 7%nat)). split; [reflexivity|lia]. }
  constructor. { right. right. exists 8, (Ld64 200%nat (Binary BAdd (Var 7%nat) (Const (W 1)))). split; [reflexivity|lia]. }
  constructor. { right. right. exists 9, (Var 23%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 10, (Var 24%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 11, (Var 28%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 12, (Const (W 0)). split; [reflexivity|lia]. }
  constructor. { right. right. exists 13, (Const (W 0)). split; [reflexivity|lia]. }
  constructor. { left. reflexivity. }
  constructor. { left. reflexivity. }
  constructor. { right. right. exists 12, (Var 31%nat). split; [reflexivity|lia]. }
  constructor. { right. right. exists 13, (Var 32%nat). split; [reflexivity|lia]. }
  constructor.
Qed.

Lemma stable : frame 29 (append_code writes Skip) = true.
Proof. reflexivity. Qed.

Local Opaque append_code AguaCheckerSourceProgram exec invoke run W U add sub mul.

Theorem middle k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (append_code middleCode Skip) s = Ok (sig,t) ->
  Grows (heap s) (heap t).
Proof.
  intro Body. rewrite cut in Body.
  destruct (separate_body _ _ initial _ _ _ _ initial_frame Body) as (mid & Enter & Build).
  pose proof (step_sound allowed k (ready _) _ _ _ _ safe Enter) as Prefix.
  cbn [step evalE evalArgs bind] in Build. rewrite invoke_from_run in Build.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [W 14] (heap mid))
    as [[ptr allocatedHeap]|err] eqn:Alloc; cbn [bind setLocs hd tl] in Build; [|discriminate].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Fit & _).
  assert (Width : U (W 14) = 14) by (rewrite U_W; reflexivity).
  assert (Lower : top (heap mid) <= U (hd (W 0) ptr)) by lia.
  assert (Room : U (hd (W 0) ptr) + 14 < wordModulus) by lia.
  match type of Build with
  | step _ _ _ ?after = _ =>
      pose proof (fields k (top (heap mid)) 29%nat 14 writes after sig t (ready _)
        stable checked_writes (proj1 Grow) Lower Room Build) as Filled
  end.
  exact (chain _ _ _ Prefix (join _ _ _ _ Grow Filled)).
Qed.

End AguaLPendingIwRecMiddle.
Print Assumptions AguaLPendingIwRecMiddle.safe
  AguaLPendingIwRecMiddle.checked_writes
  AguaLPendingIwRecMiddle.middle.
