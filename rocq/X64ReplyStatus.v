(** Execute the successful check_a return, or any of the three stopped
    destinations, to the first ca_finish instruction. The successful
    return proves the nine-result physical ABI for a singleton source
    value. No earlier ABI reply or comparison theorem is used. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage X64ReservedRows
  X64CheckerCallBytes X64FrontRejectSource X64DriverCheckAReturn
  X64DriverCheckAComplete X64ReplyRows X64ReplyResult
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory
  AguaLStatementPost AguaLStatementContract AguaLCompilerOutcome
  AguaL AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64ExecutionBound X64NumericExecution
  X64CodeOverlay X64AbiMemRelHidden X64InternalImage X64ReservedRows
  X64CheckerCallBytes X64FrontRejectSource X64DriverCheckAReturn
  X64DriverCheckAComplete X64ReplyRows X64ReplyResult
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory AguaLProtectedMemory
  AguaLStatementPost AguaLStatementContract AguaLCompilerOutcome.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyStatus.
Local Opaque drive numericExecute checkerTable checkOriginal checkerImage.
Definition finishPC b := offset (replyStart b) 28.

Lemma reply_return b : afterCall b = offset (replyStart b) 0.
Proof.
  rewrite offset_zero. unfold afterCall, burnPC, replyStart, offset.
  rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma reply_address b i :
  offset (replyStart b) i = W (b + 1763536 + Z.of_nat i).
Proof. unfold replyStart,offset. rewrite U_W, W_add_mod. reflexivity. Qed.

Local Lemma write_result G d i off target next :
  layoutTable G = checkerTable -> U (regs d R15) = Z.of_nat (tableAddress G) ->
  off = 42888+8*Z.of_nat (i-6)%nat ->
  (exists z, load 8 (dmem d) (resultCell G i) = Some z) ->
  forall bits,
  choose (Effect d target next (Mov64 (Mem (slot R15 off)) (Imm 0))) bits =
  Some (State (clearCell G i d) next,bits).
Proof.
  intros Table Base -> [z Owned] bits.
  unfold Effect. cbn [interp readOp writeRM]. unfold writeMem.
  rewrite (checker_result_address G d i Table Base), Owned. reflexivity.
Qed.

Local Ltac mov_zero :=
  intro bits; unfold Effect; cbn [interp readOp]; rewrite writeReg64; reflexivity.

Local Lemma through_registers b d :
  Slice (replyStart b) replyOctets (dmem d) ->
  Direct 6 (State d (offset (replyStart b) 0))
    (State (clearRegs d) (offset (replyStart b) 100)).
Proof.
  intro Code.
  eapply (direct_step d (State d (offset (replyStart b) 65)) (reply_0 b) Code);
    [intro bits; reflexivity|].
  eapply (direct_step d _ (reply_65 b) Code); [mov_zero|].
  eapply (direct_step (setReg d RDI (W 0)) _ (reply_72 b) Code); [mov_zero|].
  set (t := setReg (setReg d RDI (W 0)) R8 (W 0)).
  eapply (direct_step t _ (reply_79 b) Code); [mov_zero|].
  eapply (direct_step (setReg t R9 (W 0)) _ (reply_86 b) Code); [mov_zero|].
  eapply (direct_step (setReg (setReg t R9 (W 0)) R10 (W 0)) _ (reply_93 b) Code);
    [mov_zero|].
  apply direct_end.
Qed.

Record Status b G input pins s d : Prop := {
  st_code : LoadedImage (checkerImage b) (dmem d);
  st_frame : GPost G (stackHigh G) (machine s) d;
  st_reply : ProgramOutcome G (checkOriginal input pins) d
}.

(** A compiler exit need not record the inspected frontend branch or
    the stronger per-prefix counter bound stored in Normal. *)
Theorem value_status b G input pins m s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  LayoutApart (checkerImage b) G ->
  pc s = afterCall b -> U (regs (machine s) R15) = Z.of_nat (tableAddress G) ->
  MemRel G m (dmem (machine s)) -> LoadedImage (checkerImage b) (dmem (machine s)) ->
  checkOriginal input pins = AguaL.Ok ([regs (machine s) RAX],m) ->
  let d := successful G (machine s) in
  Direct 11 s (State d (finishPC b)) /\
  Status b G input pins s d /\
  regs d RAX = regs (machine s) RAX /\ regs d RDX = W 0 /\
  MemRel G m (dmem d) /\ ProgramResults G [regs (machine s) RAX] d.
Proof.
  assert (finish : forall d, Slice (replyStart b) replyOctets (dmem d) ->
      Direct 2 (State d (offset (replyStart b) 133)) (State (setReg d RDX (W 0)) (finishPC b))).
  { intros d C.
    eapply (direct_step d (State (setReg d RDX (W 0)) (offset (replyStart b) 140))
      (reply_133 b) C); [mov_zero|].
    eapply (direct_step (setReg d RDX (W 0)) (State (setReg d RDX (W 0)) (finishPC b))
      (reply_140 b) C); [intro bits; reflexivity|apply direct_end]. }
  intros Low High Layout Table Apart PC Base Heap Image Source.
  destruct s as [u p].
  cbn [pc machine] in PC,Base,Heap,Image |- *. subst p.
  pose proof (reply_slice b (dmem u) Low High Image) as Code.
  set (d5 := clearRegs u). set (d6 := clearCell G 6 d5).
  set (d7 := clearCell G 7 d6). set (d8 := clearCell G 8 d7).
  assert (R5 : InPlace (checkerImage b) G m d5).
  { constructor; [exact Heap|exact Base|exact Image]. }
  destruct (cleared_cell _ G m 6 d5 Layout Table Apart ltac:(lia) R5) as [O6 [R6 P6]].
  destruct (cleared_cell _ G m 7 d6 Layout Table Apart ltac:(lia) R6) as [O7 [R7 P7]].
  destruct (cleared_cell _ G m 8 d7 Layout Table Apart ltac:(lia) R7) as [O8 [R8' P8]].
  destruct R6 as [_ B6 I6]. destruct R7 as [_ B7 I7]. destruct R8' as [H8 _ I8].
  pose proof (upper_zeros G u Layout Table) as Results.
  split.
  - rewrite reply_return.
    refine (direct_more 6 5 _ _ _ (through_registers b u Code) _).
    pose proof (reply_slice b (dmem d6) Low High I6) as C6.
    pose proof (reply_slice b (dmem d7) Low High I7) as C7.
    pose proof (reply_slice b (dmem d8) Low High I8) as C8.
    eapply (direct_step d5 (State d6 (offset (replyStart b) 111)) (reply_100 b) Code).
    + exact (write_result G d5 6 42888 _ _ Table Base eq_refl O6).
    + eapply (direct_step d6 (State d7 (offset (replyStart b) 122)) (reply_111 b) C6).
      * exact (write_result G d6 7 42896 _ _ Table B6 eq_refl O7).
      * eapply (direct_step d7 (State d8 (offset (replyStart b) 133)) (reply_122 b) C7).
        -- exact (write_result G d7 8 42904 _ _ Table B7 eq_refl O8).
        -- exact (finish d8 C8).
  - assert (done : forall d, LoadedImage (checkerImage b) (dmem d) ->
      Pres G (stackHigh G) (dmem u) (dmem d) ->
      regs d RBP = regs u RBP -> regs d RAX = regs u RAX ->
      MemRel G m (dmem d) ->
      ProgramResults G [regs u RAX] (setReg d RDX (W 0)) ->
      let z := setReg d RDX (W 0) in
      Status b G input pins (State u (afterCall b)) z /\
      regs z RAX = regs u RAX /\ regs z RDX = W 0 /\
      MemRel G m (dmem z) /\ ProgramResults G [regs u RAX] z).
    { intros d C P BP AX H R z.
      split; [|exact (conj AX (conj eq_refl (conj H R)))].
      constructor.
      - exact C.
      - constructor; assumption.
      - right. rewrite Source. exact (conj eq_refl (conj R H)). }
    exact (done d8 I8
      (@pres_trans G (stackHigh G) (dmem u) (dmem d6) (dmem d8)
        P6 (@pres_trans G (stackHigh G) (dmem d6) (dmem d7) (dmem d8) P7 P8))
      eq_refl eq_refl H8 Results).
Qed.

Theorem normal_status b G input pins m s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  LayoutApart (checkerImage b) G -> Normal b G input pins m s ->
  let d := successful G (machine s) in
  Direct 11 s (State d (finishPC b)) /\
  Status b G input pins s d /\
  regs d RAX = regs (machine s) RAX /\ regs d RDX = W 0 /\
  MemRel G m (dmem d) /\ ProgramResults G [regs (machine s) RAX] d.
Proof.
  intros Low High Layout Table Apart N.
  destruct N as [PC _ Base _ Heap Image Source _].
  exact (value_status b G input pins m s Low High Layout Table Apart
    PC Base Heap Image (proj2 Source)).
Qed.

Definition failed d := setReg (setReg d RAX (regs d RBX)) RDX (W 2).
Lemma abort_path b d :
  Slice (replyStart b) replyOctets (dmem d) ->
  Direct 2 (State d (offset (replyStart b) 18)) (State (failed d) (finishPC b)).
Proof.
  intro Code. eapply (direct_step d _ (reply_18 b) Code).
  - intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
  - eapply (direct_step (setReg d RAX (regs d RBX)) _ (reply_21 b) Code);
      [mov_zero|apply direct_end].
Qed.

(** Stopped itself specifies only PC and source facts. Supply the current
    linked image at that state, not the image from the earlier entry. *)
Theorem stopped_status b G input pins s :
  0 <= b -> 2633170 + b < wordModulus ->
  LoadedImage (checkerImage b) (dmem (machine s)) ->
  Stopped b input pins s ->
  exists n d, Direct n s (State d (finishPC b)) /\
    Status b G input pins s d /\
    ((n = 2%nat /\ pc s = exhaustedPC b /\ regs d RDX = W 1 /\
       regs d RAX = regs (machine s) RAX) \/
     (exists e, (n = 2%nat \/ n = 3%nat) /\ e <> AguaL.OutOfFuel /\
       checkOriginal input pins = AguaL.Error e /\
       regs d RDX = W 2 /\ regs d RAX = errorCode e)).
Proof.
  intros Low High Image Stop.
  pose proof (reply_slice b _ Low High Image) as Code.
  destruct s as [d p]. cbn [machine] in Image,Code |- *.
  destruct Stop as [PC|(e & Live & Choice & _ & Error)].
  - cbn [pc] in PC. subst p. exists 2%nat,(setReg d RDX (W 1)). split.
    + assert (E : exhaustedPC b = offset (replyStart b) 2).
      { unfold exhaustedPC. rewrite reply_address. f_equal. lia. }
      rewrite E. eapply (direct_step d _ (reply_2 b) Code); [mov_zero|].
      eapply (direct_step (setReg d RDX (W 1)) _ (reply_9 b) Code);
        [intro bits; reflexivity|apply direct_end].
    + split; [|left; repeat split; reflexivity].
      constructor; [exact Image|constructor; [reflexivity|apply pres_refl]|left; reflexivity].
  - destruct Choice as [[PC [_ Plain]]|[PC AbortedHere]]; cbn [pc] in PC; subst p.
    + set (u := setReg d RBX (W 0)). exists 3%nat,(failed u). split.
      * assert (E : W (b+1763547) = offset (replyStart b) 11).
        { rewrite reply_address. f_equal. lia. }
        rewrite E. eapply (direct_step d (State u (offset (replyStart b) 18))
          (reply_11 b) Code); [mov_zero|exact (abort_path b u Code)].
      * split.
        -- constructor; [exact Image|constructor; [reflexivity|apply pres_refl]|].
           right. rewrite Error. destruct e; [contradiction| | |];
             exact (conj eq_refl (eq_sym Plain)).
        -- right. exists e. split; [right; reflexivity|].
           exact (conj Live (conj Error (conj eq_refl (eq_sym Plain)))).
    + subst e. exists 2%nat,(failed d). split.
      * assert (E : W (b+1763554) = offset (replyStart b) 18).
        { rewrite reply_address. f_equal. lia. }
        rewrite E. exact (abort_path b d Code).
      * split.
        -- constructor; [exact Image|constructor; [reflexivity|apply pres_refl]|].
           right. rewrite Error. split; reflexivity.
        -- right. exists (AguaL.Aborted (regs d RBX)). split; [left; reflexivity|].
           exact (conj Live (conj Error (conj eq_refl eq_refl))).
Qed.
End X64ReplyStatus.
