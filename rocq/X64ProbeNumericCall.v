(** Spill and reload the initial anonymous hash and enter nanon_find.
    Use the existing frame and data invariants at each paired step. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64MemoryOwnership X64CompilerBin X64CallHoare X64SetupStoreBytes
  X64CheckerCallBytes X64CheckAPinStart X64PresizeFrame X64PresizeGroups
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameDispatch
  X64InternNanonBytes AguaLHeapView AguaLCompilerLeaf AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush X64InternNanonHead X64ReaderNumericStep
  X64ProbeNumericBytes.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames X64Frames X64FullFrame
  X64MemoryOwnership X64CompilerBin X64CallHoare X64SetupStoreBytes
  X64CheckerCallBytes X64CheckAPinStart X64PresizeFrame X64PresizeGroups
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameDispatch
  X64InternNanonBytes AguaLHeapView AguaLCompilerLeaf AguaLCompilerFuel
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackFrames AguaLStackOwnership
  AguaLPhysicalCallPush X64InternNanonHead X64ReaderNumericStep
  X64ProbeNumericBytes.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ProbeNumericCall.
Local Opaque load.

Lemma paired_intern_nanon_stack b n Q d limit :
  InternNanonImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 272 <= U (regs d RSP) ->
  InternNanonPath b n Q (State (nanonReserved (nanonTested d limit)) (internNanonOffset b 23)) ->
  InternNanonPath b (5+n) Q (State d (anonPC b)).
Proof.
  intros Image Read Room Next. rewrite <- intern_nanon_start.
  eapply (paired_intern_nanon_step b _ _ d _ _ _ (intern_nanon_code_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_intern_nanon_step b _ _ _ _ _ _ (intern_nanon_code_3 b)); [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply (paired_intern_nanon_step b _ _ _ _ _ _ (intern_nanon_code_7 b)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (InternNanonPath b (2+n) Q (State (nanonTested d limit) (internNanonOffset b 13))).
  eapply (paired_intern_nanon_step b _ _ _ _ _ _ (intern_nanon_code_13 b)); [exact Image|].
  cbn [interp]. rewrite (nanon_enough d limit Room). cbn [All].
  eapply (paired_intern_nanon_step b _ _ _ _ _ _ (intern_nanon_code_19 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. exact Next.
Qed.

Lemma paired_nanon_arguments b G m ret origin d n Q :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonFrame b G m origin d -> NameSlot d 6 ret -> regs d R14 = regs origin R14 ->
  (forall t, NanonLocals b G m ret origin t -> regs t R14 = regs origin R14 ->
    regs t RDI = W 0 -> regs t R8 = nanonHash ->
    InternNanonPath b n Q (State t (internNanonOffset b 48))) ->
  InternNanonPath b (4+n) Q (State d (internNanonOffset b 23)).
Proof.
  intros Layout Apart Frame Ret Fuel Next.
  pose (x := setReg d RAX nanonHash).
  assert (Same : Unchanged d x) by (constructor; reflexivity).
  pose proof (nanon_unchanged b G m origin d x Frame Same) as F1.
  destruct (nanon_frame_store b G m origin x 0 nanonHash Layout Apart F1 ltac:(lia))
    as [Owned F2].
  pose (y := pinWrite x 0 nanonHash).
  assert (Hash : NameSlot y 0 nanonHash) by exact (name_slot_store x 0 nanonHash).
  assert (Return : NameSlot y 6 ret).
  { exact (reader_slot_other x 0 6 nanonHash ret ltac:(lia) ltac:(lia) ltac:(lia)
      (reader_slot_unchanged d x 6 ret Same Ret)). }
  pose proof (nn_image _ _ _ _ _ F2) as Image.
  eapply (paired_intern_nanon_step b _ _ d _ _ _ (intern_nanon_code_23 b));
    [exact (nn_image _ _ _ _ _ Frame)|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (paired_intern_nanon_step b _ _ x _ _ _ (intern_nanon_code_33 b));
    [exact (nn_image _ _ _ _ _ F1)|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite name_sp0.
  apply writeMem_wp. split; [exact Owned|].
  eapply (paired_intern_nanon_step b _ _ y _ _ _ (intern_nanon_code_37 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (z := setReg y RDI (W 0)).
  eapply (paired_intern_nanon_step b _ _ z _ _ _ (intern_nanon_code_44 b)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U nanonHash).
  split; [rewrite name_sp0; exact Hash|]. rewrite W_U, writeReg64. cbn [All].
  pose (t := setReg z R8 nanonHash).
  assert (Stable : Unchanged y t) by (constructor; reflexivity).
  apply (Next t); [|exact Fuel|reflexivity|reflexivity].
  constructor.
  - exact (nanon_unchanged b G m origin y t F2 Stable).
  - exact (reader_slot_unchanged y t 0 nanonHash Stable Hash).
  - exact (reader_slot_unchanged y t 6 ret Stable Return).
Qed.

Lemma paired_nanon_burn b d n Q :
  InternNanonImage b (dmem d) ->
  InternNanonPath b n Q (State (burned d)
    (if U (regs d R14) =? 0 then exhaustedPC b else internNanonOffset b 58)) ->
  InternNanonPath b (2+n) Q (State d (internNanonOffset b 48)).
Proof.
  intros Image Next.
  eapply (paired_intern_nanon_step b _ _ d _ _ _ (intern_nanon_code_48 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (InternNanonPath b (Datatypes.S n) Q (State (burned d) (internNanonOffset b 52))).
  eapply (paired_intern_nanon_step b _ _ _ _ _ _ (intern_nanon_code_52 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry. destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma paired_nanon_lookup_call b G m ret origin d :
  LayoutOk G -> InternNanonOffStack b G ->
  NanonLocals b G m ret origin d -> regs d R14 = regs origin R14 ->
  regs d RDI = W 0 -> regs d R8 = nanonHash -> 0 < U (regs origin R14) ->
  InternNanonPath b 3 (AtNanonFind b G m ret origin) (State d (internNanonOffset b 48)).
Proof.
  intros Layout Apart Locals Fuel Tier Arg Positive.
  pose proof (nl_frame _ _ _ _ _ _ Locals) as Frame.
  pose proof (nn_image _ _ _ _ _ Frame) as Image.
  apply (paired_nanon_burn b d 1 _ Image).
  assert (NZ : (U (regs d R14) =? 0) = false).
  { rewrite Fuel. apply Z.eqb_neq. lia. }
  rewrite NZ.
  eapply (paired_intern_nanon_step b _ _ (burned d) _ _ _ (intern_nanon_code_58 b)); [exact Image|].
  cbn [interp]. refine (call_write _ (burned d) (afterNanonFind b) (nanonFindPC b) _ _).
  - exact (@call_owned G m (burned d) 6 Layout (nn_memory _ _ _ _ _ Frame)
      (nn_bounds _ _ _ _ _ Frame) (nn_room _ _ _ _ _ Frame)).
  - exact (nanon_find_post b G m ret origin d Layout Apart Locals Fuel Tier Arg Positive).
Qed.

Lemma paired_intern_nanon_arguments b G m ret s n Q :
  LayoutOk G -> InternNanonOffStack b G -> InternNanonEntry b G m ret s ->
  (forall d, NanonLocals b G m ret (machine s) d -> regs d R14 = regs (machine s) R14 ->
    regs d RDI = W 0 -> regs d R8 = nanonHash ->
    InternNanonPath b n Q (State d (internNanonOffset b 48))) ->
  InternNanonPath b (9+n) Q s.
Proof.
  intros Layout Apart [Target Memory Bounds Space Base Ret Image] Next.
  destruct s as [d here]. cbn [pc] in Target. subst here.
  cbn [machine] in Memory, Bounds, Space, Base, Ret, Image, Next.
  pose (limit := address (stackLow G)).
  assert (Limit : U limit = Z.of_nat (stackLow G)).
  { apply address_value. pose proof (layout_stack_order Layout).
    pose proof (layout_stack_end Layout). lia. }
  assert (Read : load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit)).
  { change (load 8 (dmem d) (descriptor d 8) = Some (U limit)).
    rewrite (@descriptor_table_cell G d 8 Base). exact (mem_limit Memory). }
  apply (paired_intern_nanon_stack b (4+n) Q d limit Image Read ltac:(lia)).
  pose (t := nanonReserved (nanonTested d limit)).
  destruct (nanon_locals_bounds G (nanonTested d limit) Bounds Space) as [Stack Room].
  assert (Frame : NanonFrame b G m d t).
  { constructor; [exact Memory|exact Stack|exact Room|exact Space|reflexivity|
      exact Base|reflexivity|intros q Safe; reflexivity|exact Image]. }
  exact (paired_nanon_arguments b G m ret d t n Q Layout Apart Frame
    (nanon_slot_ret d t ret eq_refl Ret) eq_refl Next).
Qed.

Theorem paired_intern_nanon_find b G m ret s :
  LayoutOk G -> InternNanonOffStack b G -> InternNanonEntry b G m ret s ->
  0 < U (regs (machine s) R14) ->
  InternNanonPath b 12 (AtNanonFind b G m ret (machine s)) s.
Proof.
  intros Layout Apart Entry Positive.
  apply (paired_intern_nanon_arguments b G m ret s 3 _ Layout Apart Entry).
  intros d Locals Fuel Tier Arg.
  exact (paired_nanon_lookup_call b G m ret (machine s) d Layout Apart Locals Fuel Tier Arg Positive).
Qed.

End X64ProbeNumericCall.
