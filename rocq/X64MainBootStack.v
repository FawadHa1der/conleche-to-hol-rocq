(** Concrete main-ABI input. argv[0] and argv[1] point to "a",
    argv[2] is NULL. The 48 save bytes have no prescribed values.
    Main writes the actual saved words into them. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64OutputExecution X64MainTail X64MainReturnFrame X64MainArgv X64MainDec32
  X64MainJointFrame X64MainBootFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64OutputExecution X64MainTail X64MainReturnFrame X64MainArgv X64MainDec32
  X64MainJointFrame X64MainBootFrame AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainBootStack.

Definition stack sp (old : memory) q :=
  if (Z.of_nat sp <=? U q) && (U q <? Z.of_nat (sp+440)) then
    match old q with Some x => Some x | None => Some (B 0) end
  else old q.
Definition argsMemory sp target old :=
  seed (seed (seed (seed (seed (stack sp old) (sp+432) (W 97))
    (sp+416) (W 0)) (sp+408) (filename sp)) (sp+400) (filename sp)) (sp+384) target.
Definition initial sp target d :=
  setMem (setReg (setReg (setReg d RSP (AguaLPhysicalLayout.address (sp+384))) RDI (W 2))
    RSI (AguaLPhysicalLayout.address (sp+400))) (argsMemory sp target (dmem d)).

Local Opaque load store W U.
Lemma untouched sp x y m v :
  Wide sp -> (x+8 <= y < sp+440)%nat ->
  seed m x v (AguaLPhysicalLayout.address y) = m (AguaLPhysicalLayout.address y).
Proof.
  unfold Wide,seed. intros Fit Above. apply store_outside. intros j J.
  rewrite address_offset. intro Eq. apply (f_equal U) in Eq.
  rewrite !address_value in Eq by lia. lia.
Qed.

Lemma previous sp x y m v :
  Wide sp -> (x+8 <= y <= sp+432)%nat ->
  load 8 (seed m x v) (AguaLPhysicalLayout.address y) = load 8 m (AguaLPhysicalLayout.address y).
Proof.
  intros Fit Above. apply load_ext. intros i I. rewrite address_offset.
  apply (untouched sp); [exact Fit|lia].
Qed.

Lemma pathname sp target old :
  Wide sp -> Name sp (argsMemory sp target old).
Proof.
  intro Fit.
  assert (Core : Name sp (seed (stack sp old) (sp+432) (W 97))).
  { unfold Name,filename,seed. rewrite U_W.
    change (store 8 (stack sp old) (AguaLPhysicalLayout.address (sp+432)) 97 (AguaLPhysicalLayout.address (sp+432)) = Some (B 97) /\
      store 8 (stack sp old) (AguaLPhysicalLayout.address (sp+432)) 97 (AguaLPhysicalLayout.address (sp+433)) = Some (B 0)).
    pose proof (@store_at 8 (stack sp old) (AguaLPhysicalLayout.address (sp+432)) 97 0 ltac:(lia)
      ltac:(unfold wordModulus; lia)) as A.
    pose proof (@store_at 8 (stack sp old) (AguaLPhysicalLayout.address (sp+432)) 97 1 ltac:(lia)
      ltac:(unfold wordModulus; lia)) as N.
    rewrite offset_zero in A. rewrite address_offset in N.
    replace (sp+432+1)%nat with (sp+433)%nat in N by lia. exact (conj A N). }
  unfold Name,filename,argsMemory. split; repeat rewrite (untouched sp) by (exact Fit || lia).
  - exact (proj1 Core).
  - exact (proj2 Core).
Qed.

Lemma keep_owned m x v q : Owned m q -> Owned (seed m x v) q.
Proof. exact (@store_ownership 8 m (AguaLPhysicalLayout.address x) (U v) q). Qed.

Lemma filled sp old target x :
  Wide sp -> (sp <= x < sp+440)%nat ->
  Owned (argsMemory sp target old) (AguaLPhysicalLayout.address x).
Proof.
  unfold Wide. intros Fit Inside. unfold argsMemory.
  do 5 apply keep_owned.
  unfold Owned,stack. rewrite address_value by lia.
  rewrite (proj2 (Z.leb_le (Z.of_nat sp) (Z.of_nat x)) ltac:(lia)),
    (proj2 (Z.ltb_lt (Z.of_nat x) (Z.of_nat (sp+440))) ltac:(lia)).
  destruct (old (AguaLPhysicalLayout.address x)); eexists; reflexivity.
Qed.

Theorem arguments sp target d :
  Wide sp ->
  let first := initial sp target d in
  ArgumentsAt sp target first /\
  load 8 (dmem first) (AguaLPhysicalLayout.address (sp+400)) = Some (U (filename sp)) /\
  load 8 (dmem first) (AguaLPhysicalLayout.address (sp+416)) = Some (U (W 0)).
Proof.
  intros Fit first. change (dmem first) with (argsMemory sp target (dmem d)).
  split.
  - unfold ArgumentsAt. change (dmem first) with (argsMemory sp target (dmem d)).
    split; [reflexivity|]. split.
    + unfold Incoming,argsMemory. apply seed_read.
    + split; [intros x At; apply filled; [exact Fit|lia]|].
      split.
      * change (sign32 (lo32 (U (W 2))) = 2). rewrite low_word by lia. reflexivity.
      * split; [reflexivity|]. split.
        -- unfold argsMemory. repeat rewrite (previous sp) by (exact Fit || lia).
           apply seed_read.
        -- split; [exact (pathname _ _ _ Fit)|].
           apply (proj2 (@load_owned 8 _ _)). intros i I.
           rewrite address_offset. apply filled; [exact Fit|lia].
  - unfold argsMemory. split; repeat rewrite (previous sp) by (exact Fit || lia);
      apply seed_read.
Qed.

End X64MainBootStack.
Print Assumptions X64MainBootStack.arguments.
