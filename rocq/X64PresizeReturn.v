(** Successful ca_f_presize_tables epilogue. The jump at +790 skips
    the MOV at +792. RET reads the caller's word from the current memory
    after ADD has released the five local words. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64CompilerBin AguaLStackFrames
  X64PinLoopExit X64PresizeBytes X64PresizeBodyBytes X64PresizeOps.
Import X64Words X64 X64CompilerBin AguaLStackFrames
  X64PinLoopExit X64PresizeBytes X64PresizeBodyBytes X64PresizeOps.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeReturn.

Definition presizeReleased d :=
  let zero := setReg d RAX (W 0) in
  let old := regs zero RSP in
  let sp := add (W 40) old in
  setReg (setFlags zero (addFlags (W 40) old sp)) RSP sp.

Definition presizeReturned d :=
  setReg (presizeReleased d) RSP (add (regs (presizeReleased d) RSP) (W 8)).

Lemma presize_released_stack origin d :
  regs d RSP = sub (regs origin RSP) (W 40) ->
  regs (presizeReleased d) RSP = regs origin RSP.
Proof.
  intro Stack. change (add (W 40) (regs d RSP) = regs origin RSP).
  rewrite Stack, add_comm. apply sub_add_restore.
Qed.

Theorem presize_return_steps b origin d (Q : state -> Prop) :
  TotalImage b (dmem d) ->
  regs d RSP = sub (regs origin RSP) (W 40) ->
  load 8 (dmem d) (regs origin RSP) = Some (U (afterPresizeCall b)) ->
  Q (State (presizeReturned d) (afterPresizeCall b)) ->
  totalRun b 4 Q (State d (presizeOffset b 783)).
Proof.
  intros Image Stack Read Next.
  eapply (total_step b _ _ d _ _ _ (total_op_783 b)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (total_step b _ _ (setReg d RAX (W 0)) _ _ _ (total_op_790 b)); [exact Image|].
  change (totalRun b 2 Q (State (setReg d RAX (W 0)) (presizeOffset b 799))).
  eapply (total_step b _ _ (setReg d RAX (W 0)) _ _ _ (total_op_799 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (total_step b _ _ (presizeReleased d) _ _ _ (total_op_803 b)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (U (afterPresizeCall b)). split.
  - rewrite (presize_released_stack origin d Stack). exact Read.
  - rewrite W_U. exact Next.
Qed.

Record PresizeReturned b origin d s : Prop := {
  presize_return_pc : pc s = afterPresizeCall b;
  presize_return_zero : regs (machine s) RAX = W 0;
  presize_return_stack : regs (machine s) RSP = add (regs origin RSP) (W 8);
  presize_return_memory : dmem (machine s) = dmem d;
  presize_return_vectors : zmms (machine s) = zmms d;
  presize_return_registers : forall r, r <> RAX -> r <> RSP ->
    regs (machine s) r = regs d r;
  presize_return_flags : status (machine s) =
    addFlags (W 40) (regs d RSP) (add (W 40) (regs d RSP))
}.

Lemma presize_return_fields b origin d :
  regs d RSP = sub (regs origin RSP) (W 40) ->
  PresizeReturned b origin d (State (presizeReturned d) (afterPresizeCall b)).
Proof.
  intro Stack. constructor.
  - reflexivity.
  - reflexivity.
  - change (add (regs (presizeReleased d) RSP) (W 8) = add (regs origin RSP) (W 8)).
    now rewrite (presize_released_stack origin d Stack).
  - reflexivity.
  - reflexivity.
  - intros r AwayAX AwaySP. unfold presizeReturned, presizeReleased.
    cbn [machine regs setReg setFlags]. now repeat rewrite putReg_other by assumption.
  - reflexivity.
Qed.

Theorem actual_presize_return b origin d :
  TotalImage b (dmem d) ->
  regs d RSP = sub (regs origin RSP) (W 40) ->
  load 8 (dmem d) (regs origin RSP) = Some (U (afterPresizeCall b)) ->
  totalRun b 4 (PresizeReturned b origin d) (State d (presizeOffset b 783)).
Proof.
  intros Image Stack Read.
  exact (presize_return_steps b origin d (PresizeReturned b origin d) Image Stack Read
    (presize_return_fields b origin d Stack)).
Qed.

End X64PresizeReturn.
Print Assumptions X64PresizeReturn.presize_return_steps.
Print Assumptions X64PresizeReturn.presize_return_fields.
Print Assumptions X64PresizeReturn.actual_presize_return.
