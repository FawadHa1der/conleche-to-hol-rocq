(** check_a immediately after RET from presize_tables. checker.s lines
    49972–49975, PIE VA [0x1c2592,0x1c25a6), file offset 0x1c1592 in the
    ELF pinned by X64DeclineBytes. The SHA256 of the 20 bytes is
    65e14d90a5cf7f4ac507dcaa935df558ccece2eb5e66fcdc49453bf942b1a6dd.
    The result is spilled before testing fuel and pushing the new return
    address. No instruction of intern_reserved_pins executes here. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CallHoare X64DeclineBytes X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes X64CheckAPinBytes
  X64CheckAPinStart X64PinLoopExit AguaLCompilerLeaf AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Frames X64MemoryOwnership X64CallHoare X64DeclineBytes X64SetupStoreBytes
  X64CheckerCallBytes X64CheckModeBytes X64CheckACapBytes X64CheckAPinBytes
  X64CheckAPinStart X64PinLoopExit AguaLCompilerLeaf AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation
  AguaLPhysicalMemoryFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLPhysicalCallPush.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64InternCallBytes.

Definition internCallBytes : list Z := [
  72;137;68;36;16; 73;131;238;1; 15;130;49;195;254;255; 232;34;72;4;0].
Definition InternImage b m := BytesAt m (afterPresizeCall b) (map B internCallBytes).
Definition internOffset b i := offset (afterPresizeCall b) i.
Definition afterInternCall b := internOffset b 20.
Definition internPC b := W (b + 2125256).
Definition InternOffStack b G :=
  forall i, (i < 20)%nat -> ~ InStack G (Z.to_nat (U (internOffset b i))).

Lemma intern_start b : internOffset b 0 = afterPresizeCall b.
Proof. apply offset_zero. Qed.
Lemma intern_address b i : internOffset b i = W (b + 1844626 + Z.of_nat i).
Proof.
  unfold internOffset, afterPresizeCall. rewrite pin_address. unfold offset.
  rewrite U_W, W_add_mod. f_equal. lia.
Qed.
Lemma intern_addresses b : PinFits b ->
  U (internPC b) = b + 2125256 /\
  forall i, (i <= 20)%nat -> U (internOffset b i) = b + 1844626 + Z.of_nat i.
Proof.
  intros [Low High]. unfold internPC. rewrite U_W.
  split; [apply Z.mod_small; lia|]. intros i Bound.
  rewrite intern_address, U_W. apply Z.mod_small; lia.
Qed.

Definition internLabels b name :=
  if String.eqb name "ca_exhausted" then exhaustedPC b
  else if String.eqb name "ca_f_intern_reserved_pins" then internPC b
  else W 0.
Definition internTransfer b p width (op : string -> instruction) name delta :=
  if eqb (W (U p + Z.of_nat width + delta)) (internLabels b name)
  then Some (op name,width) else None.

Definition decodeInternCall b p (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 72 :: 137 :: 68 :: 36 :: disp :: _ =>
      Some (Mov64 (Mem (slot RSP (signExtend8 disp))) (RM (Reg RAX)),5%nat)
  | 73 :: 131 :: 238 :: imm :: _ =>
      Some (Bin Sub (Reg R14) (Imm (signExtend8 imm)),4%nat)
  | 15 :: 130 :: a :: c :: d :: e :: _ =>
      internTransfer b p 6 (JumpIf CB) "ca_exhausted" (modeDisp32 a c d e)
  | 232 :: a :: c :: d :: e :: _ =>
      internTransfer b p 5 Call "ca_f_intern_reserved_pins" (modeDisp32 a c d e)
  | _ => None
  end.

Definition internFetch b m p :=
  match decodeInternCall b p (currentBytes m p 6) with
  | Some (op,width) => Some (op,offset p width)
  | None => None
  end.
Definition internExecutable b m := Executable (internLabels b) (internFetch b m).
Fixpoint internRun b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => All (internRun b k Q)
      (execute (internExecutable b (dmem (machine s))) s)
  end.

Definition internPiece i width := firstn width (skipn i (map B internCallBytes)).
Definition InternEncoding b i width op :=
  List.length (internPiece i width) = width /\ (width <= 6)%nat /\
  forall rest, decodeInternCall b (internOffset b i) (internPiece i width ++ rest) =
    Some (op,width).
Lemma intern_fetch b m i width op : InternEncoding b i width op -> InternImage b m ->
  internFetch b m (internOffset b i) = Some (op,internOffset b (i+width)).
Proof.
  intros [Size [Width Decode]] Image.
  assert (Bytes : BytesAt m (internOffset b i) (internPiece i width)).
  { exact (subpiece_loaded _ _ _ i width Image). }
  destruct (current_prefix 6 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  unfold internFetch. rewrite Window, Decode. unfold internOffset. now rewrite offset_add.
Qed.
Lemma intern_step b n Q d i width op :
  InternEncoding b i width op -> InternImage b (dmem d) ->
  All (internRun b n Q)
    (interp (internLabels b) (internOffset b (i+width)) op d
      (fun t => Done (State t (internOffset b (i+width)))) (fun a t => Done (State t a))) ->
  internRun b (Datatypes.S n) Q (State d (internOffset b i)).
Proof.
  intros Decode Image Next. cbn [internRun]. unfold execute, internExecutable.
  cbn [fetch machine pc]. rewrite (intern_fetch b _ i width op Decode Image). exact Next.
Qed.

Lemma intern_relative b i n delta :
  W (U (internOffset b i) + n + delta) =
    W (b + (1844626 + Z.of_nat i + n + delta)).
Proof.
  rewrite intern_address, U_W.
  rewrite <- (Z.add_assoc ((b + 1844626 + Z.of_nat i) mod wordModulus) n delta), W_add_mod.
  f_equal. lia.
Qed.
Lemma intern_transfer b i width op name delta :
  W (b + (1844626 + Z.of_nat i + Z.of_nat width + delta)) = internLabels b name ->
  internTransfer b (internOffset b i) width op name delta = Some (op name,width).
Proof. intro At. unfold internTransfer. now rewrite intern_relative, At, eqb_refl. Qed.

Local Ltac intern_prefix := split; [reflexivity|split; [lia|intro rest]].
Lemma intern_op_0 b : InternEncoding b 0 5 (Mov64 (Mem (slot RSP 16)) (RM (Reg RAX))).
Proof. intern_prefix. reflexivity. Qed.
Lemma intern_op_5 b : InternEncoding b 5 4 (Bin Sub (Reg R14) (Imm 1)).
Proof. intern_prefix. reflexivity. Qed.
Lemma intern_op_9 b : InternEncoding b 9 6 (JumpIf CB "ca_exhausted").
Proof.
  intern_prefix.
  exact (intern_transfer b 9 6 (JumpIf CB) "ca_exhausted" (-81103) eq_refl).
Qed.
Lemma intern_op_15 b : InternEncoding b 15 5 (Call "ca_f_intern_reserved_pins").
Proof.
  intern_prefix.
  exact (intern_transfer b 15 5 Call "ca_f_intern_reserved_pins" 280610 eq_refl).
Qed.

Lemma intern_final_call b d (Q : state -> Prop) :
  InternImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterInternCall b)) (internPC b)) ->
  internRun b 3 Q (State d (internOffset b 5)).
Proof.
  intros Image Fuel Owned Next.
  eapply (intern_step b _ _ d _ _ _ (intern_op_5 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (internRun b 2 Q (State (burned d) (internOffset b 9))).
  eapply (intern_step b _ _ _ _ _ _ (intern_op_9 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (intern_step b _ _ _ _ _ _ (intern_op_15 b)); [exact Image|].
  cbn [interp]. exact (call_write Q (burned d) (afterInternCall b) (internPC b) Owned Next).
Qed.

Definition internSpill d := pinWrite d 16 (regs d RAX).
Definition internState b d := callState (burned (internSpill d)) (afterInternCall b).
Record AtIntern b G m origin s : Prop := {
  intern_target : pc s = internPC b;
  intern_memory : MemRel G m (dmem (machine s));
  intern_bounds : FrameBounds G (machine s) 0;
  intern_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  intern_fuel : U (regs (machine s) R14) = 4611686018427366522;
  intern_return : load 8 (dmem (machine s)) (regs (machine s) RSP) =
    Some (U (afterInternCall b));
  intern_exact : machine s = internState b origin
}.

Lemma intern_spill b G m d :
  LayoutOk G -> FrameBounds G d 7 -> MemRel G m (dmem d) ->
  InternOffStack b G -> InternImage b (dmem d) ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 16) = Some old) /\
  MemRel G m (dmem (internSpill d)) /\ InternImage b (dmem (internSpill d)).
Proof.
  intros Layout Bounds Memory Apart Image.
  assert (Region : StackAddresses G (region (offset (regs d RSP) 16) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 7 (16+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 7 (16+j) Bounds ltac:(lia)). }
  split; [|split].
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 16) j)).
    apply (mem_stack Memory). apply Region. exists j. split; [exact J|reflexivity].
  - unfold internSpill, pinWrite.
    eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 16) 8).
    + exact Layout.
    + exact Memory.
    + exact Region.
    + apply frame_store.
    + apply store_ownership.
  - intros i x Cell. cbn [internSpill pinWrite dmem setMem]. rewrite store_word_frame.
    + apply Image. exact Cell.
    + intros k K Same. apply (Apart i).
      * change (i < List.length (map B internCallBytes))%nat.
        apply nth_error_Some. rewrite Cell. discriminate.
      * apply Region. exists k. split; assumption.
Qed.

Theorem intern_call_steps b G m d :
  LayoutOk G -> FrameBounds G d 7 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  U (regs d R14) = 4611686018427366523 ->
  InternOffStack b G -> InternImage b (dmem d) ->
  internRun b 4 (AtIntern b G m d) (State d (afterPresizeCall b)).
Proof.
  intros Layout Bounds Room Memory Table Fuel Apart Image.
  destruct (intern_spill b G m d Layout Bounds Memory Apart Image) as [Owned [Post Code]].
  rewrite <- intern_start.
  eapply (intern_step b _ _ d _ _ _ (intern_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact Owned|].
  apply (intern_final_call b (internSpill d)).
  - exact Code.
  - change (0 < U (regs d R14)). lia.
  - exact (@call_owned G m (internSpill d) 7 Layout Post Bounds Room).
  - assert (B : FrameBounds G (burned (internSpill d)) 7).
    { unfold FrameBounds, frameTop. rewrite burned_frame by discriminate. exact Bounds. }
    assert (R : CallRoom G (burned (internSpill d))).
    { unfold CallRoom. rewrite burned_frame by discriminate. exact Room. }
    destruct (@physical_call_push G m (burned (internSpill d)) 7 (afterInternCall b)
      Layout Post B R) as [Pushed Stack].
    constructor; cbn [machine pc].
    + reflexivity.
    + exact Pushed.
    + exact Stack.
    + rewrite call_register, burned_frame by discriminate. exact Table.
    + assert (Left : U (regs (internSpill d) R14) = 4611686018427366523) by exact Fuel.
      rewrite call_register by discriminate. rewrite burned_positive_value, Left; lia.
    + apply call_return_word.
    + reflexivity.
Qed.

End X64InternCallBytes.
Print Assumptions X64InternCallBytes.intern_step.
Print Assumptions X64InternCallBytes.intern_op_9.
Print Assumptions X64InternCallBytes.intern_op_15.
Print Assumptions X64InternCallBytes.intern_call_steps.
