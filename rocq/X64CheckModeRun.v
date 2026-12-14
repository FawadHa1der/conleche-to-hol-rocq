(** ca_f_check selects the mode-3 branch for the checker driver. The
    conditional jumps use the actual flags from both memory comparisons.
    The local 8-byte reservation is released before the tail jump. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64CallHoare X64CompilerBin
  AguaLCompilerLeaf AguaLCompilerFuel X64CheckerCallBytes
  X64CheckModeBytes X64CheckModeInput.
Import ListNotations X64Words X64 X64Proofs X64CallHoare X64CompilerBin
  AguaLCompilerLeaf AguaLCompilerFuel X64CheckerCallBytes
  X64CheckModeBytes X64CheckModeInput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckModeRun.

Definition tested d limit :=
  let dist := sub (regs d RSP) limit in
  setFlags (setReg (setReg d RAX (regs d RSP)) RAX dist)
    (subFlags dist (W 16) (sub dist (W 16))).
Definition reserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 8) (sub old (W 8)))) RSP (sub old (W 8)).
Definition compared d n := setFlags d (subFlags (W 3) (W n) (sub (W 3) (W n))).
Definition restored d :=
  let old := regs d RSP in
  setReg (setFlags d (addFlags (W 8) old (add (W 8) old))) RSP (add (W 8) old).
Definition selected d limit := compared (compared (reserved (tested d limit)) 1) 3.
Definition checkAState d limit := restored (burned (setReg (selected d limit) RDI (W 0))).

Lemma stack_enough d limit : U limit + 16 <= U (regs d RSP) ->
  test CB (status (tested d limit)) = false.
Proof.
  intro Room. unfold tested. cbn [setFlags status]. rewrite cmp_unsigned_below.
  apply Z.ltb_ge. change (16 <= U (sub (regs d RSP) limit)).
  rewrite sub_unsigned. pose proof (U_range limit). pose proof (U_range (regs d RSP)).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma stack_guard b n Q d limit :
  CheckModeImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 8)) = Some (U limit) ->
  U limit + 16 <= U (regs d RSP) ->
  checkModeRun b n Q (State (tested d limit) (checkModePC b 17)) ->
  checkModeRun b (4+n) Q (State d (checkPC b)).
Proof.
  intros Image Read Room Next. rewrite <- check_mode_start.
  eapply step_0; [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply step_3; [exact Image|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U limit).
  split; [exact Read|]. rewrite W_U, readReg64, writeReg64. cbn [All].
  eapply step_7; [exact Image|]. cbn [interp]. rewrite readReg64. cbn [readOp].
  change (checkModeRun b (Datatypes.S n) Q (State (tested d limit) (checkModePC b 11))).
  eapply step_11; [exact Image|]. cbn [interp].
  rewrite (stack_enough d limit Room). exact Next.
Qed.

Lemma first_mode b n Q d :
  CheckModeImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 42976)) = Some 3 ->
  checkModeRun b n Q (State (compared (reserved d) 1) (checkModePC b 56)) ->
  checkModeRun b (3+n) Q (State d (checkModePC b 17)).
Proof.
  intros Image Read Next.
  eapply step_17; [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (checkModeRun b (2+n) Q (State (reserved d) (checkModePC b 21))).
  eapply step_21; [exact Image|]. cbn [interp readRM].
  apply readMem_wp. exists 3. split; [exact Read|].
  change (checkModeRun b (Datatypes.S n) Q (State (compared (reserved d) 1) (checkModePC b 29))).
  eapply step_29; [exact Image|]. exact Next.
Qed.

Lemma third_mode b n Q d :
  CheckModeImage b (dmem d) ->
  load 8 (dmem d) (addr d (slot R15 42976)) = Some 3 ->
  checkModeRun b n Q (State (compared d 3) (checkModePC b 66)) ->
  checkModeRun b (2+n) Q (State d (checkModePC b 56)).
Proof.
  intros Image Read Next.
  eapply step_56; [exact Image|]. cbn [interp readRM].
  apply readMem_wp. exists 3. split; [exact Read|].
  change (checkModeRun b (Datatypes.S n) Q (State (compared d 3) (checkModePC b 64))).
  eapply step_64; [exact Image|]. exact Next.
Qed.

Lemma check_a_jump b d (Q : state -> Prop) : CheckModeImage b (dmem d) -> 0 < U (regs d R14) ->
  Q (State (restored (burned (setReg d RDI (W 0)))) (checkAPC b)) ->
  checkModeRun b 5 Q (State d (checkModePC b 66)).
Proof.
  intros Image Fuel Next.
  eapply step_66; [exact Image|]. cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply step_73; [exact Image|]. cbn [interp readOp]. rewrite readReg64, writeReg64.
  change (checkModeRun b 3 Q (State (burned (setReg d RDI (W 0))) (checkModePC b 77))).
  eapply step_77; [exact Image|]. cbn [interp]. rewrite empty_carry.
  assert (NZ : (U (regs (setReg d RDI (W 0)) R14) =? 0) = false).
  { change ((U (regs d R14) =? 0) = false). apply Z.eqb_neq. lia. }
  rewrite NZ. cbn [All].
  eapply step_83; [exact Image|]. cbn [interp readOp]. rewrite readReg64, writeReg64.
  apply jump_check_a; [exact Image|exact Next].
Qed.

Theorem mode_three_path b d limit (Q : state -> Prop) :
  CheckModeImage b (dmem d) -> Mode3Input d limit ->
  Q (State (checkAState d limit) (checkAPC b)) ->
  checkModeRun b 14 Q (State d (checkPC b)).
Proof.
  intros Image [Read Room Mode Fuel] Next.
  eapply stack_guard with (n:=10%nat); [exact Image|exact Read|exact Room|].
  eapply first_mode with (n:=7%nat); [exact Image|exact Mode|].
  eapply third_mode with (n:=5%nat); [exact Image|exact Mode|].
  exact (check_a_jump b (selected d limit) Q Image Fuel Next).
Qed.

Record Mode3Result b d limit s : Prop := {
  mode3_target : pc s = checkAPC b;
  mode3_exact : machine s = checkAState d limit;
  mode3_argument : regs (machine s) RDI = W 0;
  mode3_distance : regs (machine s) RAX = sub (regs d RSP) limit;
  mode3_stack : regs (machine s) RSP = regs d RSP;
  mode3_remaining : U (regs (machine s) R14) = U (regs d R14) - 1;
  mode3_memory : dmem (machine s) = dmem d;
  mode3_vectors : zmms (machine s) = zmms d;
  mode3_others : forall r, r <> RAX -> r <> RDI -> r <> R14 ->
    regs (machine s) r = regs d r
}.

Lemma state_restored d limit : regs (checkAState d limit) RSP = regs d RSP.
Proof.
  change (add (W 8) (callSP d) = regs d RSP).
  rewrite add_comm. apply call_return_stack.
Qed.

Lemma restored_fuel d : regs (restored d) R14 = regs d R14.
Proof. reflexivity. Qed.

Lemma argument_fuel d limit : regs (setReg (selected d limit) RDI (W 0)) R14 = regs d R14.
Proof. reflexivity. Qed.

Lemma check_a_fields b d limit : 0 < U (regs d R14) ->
  Mode3Result b d limit (State (checkAState d limit) (checkAPC b)).
Proof.
  intro Fuel. constructor.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply state_restored.
  - cbn [machine]. unfold checkAState. rewrite restored_fuel.
    rewrite burned_positive_value, argument_fuel; [reflexivity|now rewrite argument_fuel].
  - reflexivity.
  - reflexivity.
  - intros r A D F. destruct (reg_eq_dec r RSP) as [E|Other].
    + subst r. apply state_restored.
    + cbn [machine]. unfold checkAState,restored,burned,selected,compared,reserved,tested.
      cbn [regs setReg setFlags]. now repeat rewrite putReg_other by assumption.
Qed.

Theorem check_mode_three b d limit :
  CheckModeImage b (dmem d) -> Mode3Input d limit ->
  checkModeRun b 14 (Mode3Result b d limit) (State d (checkPC b)).
Proof.
  intros Image Input. eapply mode_three_path; [exact Image|exact Input|].
  apply check_a_fields. exact (mode3_fuel _ _ Input).
Qed.
End X64CheckModeRun.
Print Assumptions X64CheckModeRun.check_mode_three.
