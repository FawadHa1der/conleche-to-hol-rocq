(** The final comparison at index 21375 branches to a store, fuel
    check and CALL. The callee inherits the heap and the pushed return
    word from the actual stores in check_a. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64CallHoare X64CheckerCallBytes X64CheckAPinBytes X64CheckAPinStart
  AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLStatementPost AguaLProtectedMemory AguaLPhysicalCallPush
  X64PinLoopFrame.
Import X64Words X64 X64Proofs X64Memory X64MemoryOwnership
  X64CallHoare X64CheckerCallBytes X64CheckAPinBytes X64CheckAPinStart
  AguaLCompilerLeaf AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLStatementPost AguaLProtectedMemory AguaLPhysicalCallPush
  X64PinLoopFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinLoopExit.

Definition finalTest d :=
  setFlags d (subFlags (W 21375) (W 21375) (sub (W 21375) (W 21375))).
Definition pinSpill d := pinWrite (finalTest d) 16 (W 0).
Definition afterPresizeCall b := pinOffset b 177.
Definition presizeState b d := callState (burned (pinSpill d)) (afterPresizeCall b).

Record AtPresize b G m s : Prop := {
  presize_target : pc s = presizePC b;
  presize_memory : MemRel G m (dmem (machine s));
  presize_bounds : FrameBounds G (machine s) 0;
  presize_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  presize_fuel : U (regs (machine s) R14) = 4611686018427366523;
  presize_return : load 8 (dmem (machine s)) (regs (machine s) RSP) =
    Some (U (afterPresizeCall b))
}.

Lemma final_compare b d n Q :
  load 8 (dmem d) (offset (regs d RSP) 40) = Some 21375 ->
  PinImage b (dmem d) ->
  pinRun b n Q (State (finalTest d) (pinOffset b 153)) ->
  pinRun b (2+n) Q (State d (pinOffset b 61)).
Proof.
  intros Index Image Next.
  eapply (pin_step b _ _ d _ _ _ (pin_op_61 b)); [exact Image|].
  cbn [interp readRM]. apply readMem_wp. exists 21375. split.
  - rewrite pin_sp40. exact Index.
  - cbn [readOp All].
    eapply (pin_step b _ _ (finalTest d) _ _ _ (pin_op_70 b)); [exact Image|].
    cbn [interp]. unfold finalTest at 1.
    cbn [status setFlags]. rewrite cmp_unsigned_above_equal, Z.ltb_irrefl.
    exact Next.
Qed.

Lemma pin_final_call b d (Q:state -> Prop) :
  PinImage b (dmem d) -> 0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterPresizeCall b)) (presizePC b)) ->
  pinRun b 3 Q (State d (pinOffset b 162)).
Proof.
  intros Image Fuel Owned Next.
  eapply (pin_step b _ _ d _ _ _ (pin_op_162 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (pinRun b 2 Q (State (burned d) (pinOffset b 166))).
  eapply (pin_step b _ _ _ _ _ _ (pin_op_166 b)); [exact Image|].
  cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite NZ. cbn [All].
  eapply (pin_step b _ _ _ _ _ _ (pin_op_172 b)); [exact Image|].
  cbn [interp]. exact (call_write Q (burned d) (afterPresizeCall b) (presizePC b) Owned Next).
Qed.

Lemma presize_post b G m d :
  LayoutOk G -> FrameBounds G d 7 -> CallRoom G d -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  U (regs d R14) = 4611686018427366524 ->
  AtPresize b G m (State (callState (burned d) (afterPresizeCall b)) (presizePC b)).
Proof.
  intros Layout Bounds Room Memory Table Fuel.
  assert (B : FrameBounds G (burned d) 7).
  { unfold FrameBounds, frameTop. rewrite burned_frame by discriminate. exact Bounds. }
  assert (R : CallRoom G (burned d)).
  { unfold CallRoom. rewrite burned_frame by discriminate. exact Room. }
  destruct (@physical_call_push G m (burned d) 7 (afterPresizeCall b) Layout
    Memory B R) as [Post Stack].
  constructor; cbn [machine pc].
  - reflexivity.
  - exact Post.
  - exact Stack.
  - rewrite call_register, burned_frame by discriminate. exact Table.
  - rewrite call_register by discriminate. rewrite burned_positive_value, Fuel; lia.
  - apply call_return_word.
Qed.

Definition ReachedPresize b G m origin s :=
  AtPresize b G m s /\
  exists t, PinKeeps origin t /\ machine s = presizeState b t.

Theorem pin_loop_exit b G m origin d i :
  LayoutOk G -> PinOffStack b G -> Z.of_nat i = 21375 ->
  PinKeeps origin d -> LoopFrame G m d i -> PinImage b (dmem d) ->
  pinRun b 6 (ReachedPresize b G m origin) (State d (pinOffset b 61)).
Proof.
  intros Layout Apart EndIndex Kept Frame Image.
  pose proof (loop_index G m d i Frame) as Index. rewrite EndIndex in Index.
  pose proof (loop_remaining G m d i Frame) as Fuel. rewrite EndIndex in Fuel.
  assert (Final : LoopFrame G m (finalTest d) i).
  { exact (pin_loop_transport G m d (finalTest d) i Frame eq_refl eq_refl eq_refl eq_refl). }
  destruct (pin_loop_store b G m (finalTest d) i 16 (W 0) Layout Apart Final Image ltac:(lia))
    as [Memory Bytes].
  apply (final_compare b d 4 (ReachedPresize b G m origin) Index Image).
  eapply (pin_step b _ _ (finalTest d) _ _ _ (pin_op_153 b)); [exact Image|].
  cbn [interp readOp writeRM]. rewrite pin_sp16. apply writeMem_wp. split.
  - exact (pin_loop_owned G m (finalTest d) i 16 Layout Final ltac:(lia)).
  - apply (pin_final_call b (pinSpill d)).
    + exact Bytes.
    + change (0 < U (regs d R14)). lia.
    + exact (@call_owned G m (pinSpill d) 7 Layout Memory
        (loop_bounds _ _ _ _ Frame) (loop_room _ _ _ _ Frame)).
    + split; [|exists d; exact (conj Kept eq_refl)].
      exact (presize_post b G m (pinSpill d) Layout (loop_bounds _ _ _ _ Frame)
        (loop_room _ _ _ _ Frame) Memory (loop_table _ _ _ _ Frame) Fuel).
Qed.
End X64PinLoopExit.
Print Assumptions X64PinLoopExit.pin_loop_exit.
