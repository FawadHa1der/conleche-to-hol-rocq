(** Full-program meaning of the mode-3 transfer at ca_f_check_a.
    The dispatcher, check_a and cap_check are looked up in the pinned
    1819-declaration inlined program. The first call of check_a returns
    into local 2. Its continuation uses check_a's recursive depth and
    the original argument locals, together with the callee's new heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLProgramRun AguaLModeDispatch
  AguaLCheckModeThree AguaCheckerInlinedPart004 AguaCheckerInlinedPart005
  AguaCheckerInlinedProgram AguaCheckerEntry X64CheckModeEntry.
Import ListNotations X64Words X64 AguaLProgramRun AguaLModeDispatch
  AguaLCheckModeThree X64CheckModeEntry.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckModeProgram.

Theorem check_a_lookup :
  AguaL.lookup AguaCheckerInlinedProgram "check_a" = Some AguaCheckerInlinedFn0174.
Proof. reflexivity. Qed.
Theorem cap_check_lookup :
  AguaL.lookup AguaCheckerInlinedProgram "cap_check" = Some AguaCheckerInlinedFn0143.
Proof. reflexivity. Qed.

(** Project the literal residual statement. The shape equality checks the
    whole first call including its result slot, name and argument list. *)
Definition checkARest :=
  match AguaL.body AguaCheckerInlinedFn0174 with
  | AguaL.Seq _ tail => tail
  | _ => AguaL.Skip
  end.
Lemma check_a_first_call :
  AguaL.body AguaCheckerInlinedFn0174 =
    AguaL.Seq (AguaL.Call [2%nat] "cap_check" []) checkARest.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerInlinedProgram AguaCheckerInlinedFn0173
  AguaCheckerInlinedFn0174 AguaCheckerInlinedFn0143 checkARest.

Definition bodyResult (r : AguaL.result (AguaL.signal * AguaL.state)) :=
  match r with
  | AguaL.Ok (signal,t) => AguaL.Ok (AguaL.retVal signal,AguaL.heap t)
  | AguaL.Error e => AguaL.Error e
  end.

Lemma run_check_a m argument fuel :
  AguaL.run AguaCheckerInlinedProgram fuel "check_a" [argument] m =
  bodyResult (AguaL.exec AguaCheckerInlinedProgram fuel
    (AguaL.body AguaCheckerInlinedFn0174) (AguaL.State m (AguaL.localsInit [argument]))).
Proof. exact (@run_lookup _ fuel _ _ [argument] m check_a_lookup). Qed.

Lemma run_cap_check m fuel :
  AguaL.run AguaCheckerInlinedProgram fuel "cap_check" [] m =
  bodyResult (AguaL.exec AguaCheckerInlinedProgram fuel
    (AguaL.body AguaCheckerInlinedFn0143) (AguaL.State m (AguaL.localsInit []))).
Proof. exact (@run_lookup _ fuel _ _ [] m cap_check_lookup). Qed.

Theorem run_select_check_a m argument fuel :
  SelectCheckA m argument ->
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "check" [] m =
  AguaL.mapResult firstResult
    (AguaL.run AguaCheckerInlinedProgram fuel "check_a" [argument] m).
Proof.
  intro Select.
  rewrite (@run_lookup _ (Datatypes.S fuel) _ _ [] m checker_entry_lookup).
  rewrite (Select AguaCheckerInlinedProgram fuel (AguaL.localsInit [])).
  unfold AguaL.run.
  destruct (AguaL.invoke AguaCheckerInlinedProgram (AguaL.exec AguaCheckerInlinedProgram fuel)
    "check_a" [argument] (AguaL.State m (AguaL.localsInit []))) as [[values t]|e]; reflexivity.
Qed.

(** A recursive call runs at fuel k and the remaining sequence still
    runs at S k. Empty return lists use the interpreter's default word. *)
Definition checkAAfterCap argument k (r : AguaL.result (list word * AguaL.mem)) :=
  match r with
  | AguaL.Ok (values,m') =>
      bodyResult (AguaL.exec AguaCheckerInlinedProgram (Datatypes.S k) checkARest
        (AguaL.setLoc (AguaL.State m' (AguaL.localsInit [argument])) 2 (hd (W 0) values)))
  | AguaL.Error e => AguaL.Error e
  end.

Theorem run_check_a_cap m argument k :
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S k) "check_a" [argument] m =
  checkAAfterCap argument k (AguaL.run AguaCheckerInlinedProgram k "cap_check" [] m).
Proof.
  rewrite run_check_a, run_cap_check, check_a_first_call, AguaL.exec_unroll.
  cbn [AguaL.step AguaL.evalArgs AguaL.bind].
  unfold AguaL.invoke. rewrite cap_check_lookup. cbn [AguaL.heap].
  destruct (AguaL.exec AguaCheckerInlinedProgram k (AguaL.body AguaCheckerInlinedFn0143)
    (AguaL.State m (AguaL.localsInit []))) as [[signal t]|e]; reflexivity.
Qed.

Corollary run_check_cap_error m argument k e :
  SelectCheckA m argument ->
  AguaL.run AguaCheckerInlinedProgram k "cap_check" [] m = AguaL.Error e ->
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k)) "check" [] m =
    AguaL.Error e.
Proof.
  intros Select Fail. rewrite (run_select_check_a m argument _ Select), run_check_a_cap, Fail.
  reflexivity.
Qed.

(** The actual register is the argument both at the call boundary and
    when check_a resumes. AtCheckA supplies the source selection proof
    produced by the 14 current-memory instruction steps. *)
Corollary at_check_a_body b G sp ready m d s fuel :
  AtCheckA b G sp ready m d s ->
  AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "check" [] m =
  AguaL.mapResult firstResult
    (bodyResult (AguaL.exec AguaCheckerInlinedProgram fuel
      (AguaL.body AguaCheckerInlinedFn0174)
      (AguaL.State m (AguaL.localsInit [regs (machine s) RDI])))).
Proof.
  intro At. rewrite <- run_check_a. apply run_select_check_a.
  exact (branch_source b G sp ready m d s At).
Qed.

Theorem at_check_a_run b G sp ready m d s fuel :
  AtCheckA b G sp ready m d s ->
  AguaL.run AguaCheckerInlinedProgram fuel "check" [] m =
  match fuel with
  | O => AguaL.Error AguaL.OutOfFuel
  | Datatypes.S O => AguaL.Error AguaL.OutOfFuel
  | Datatypes.S (Datatypes.S O) => AguaL.Error AguaL.OutOfFuel
  | Datatypes.S (Datatypes.S (Datatypes.S k)) =>
      AguaL.mapResult firstResult (checkAAfterCap (regs (machine s) RDI) (Datatypes.S k)
        (AguaL.run AguaCheckerInlinedProgram (Datatypes.S k) "cap_check" [] m))
  end.
Proof.
  intro At. pose proof (branch_source b G sp ready m d s At) as Select.
  destruct fuel as [|[|[|k]]].
  - rewrite (@run_lookup _ O _ _ [] m checker_entry_lookup). reflexivity.
  - rewrite (run_select_check_a m _ O Select), run_check_a. reflexivity.
  - rewrite (run_select_check_a m _ (Datatypes.S O) Select), run_check_a_cap, run_cap_check.
    reflexivity.
  - rewrite (run_select_check_a m _ _ Select), run_check_a_cap. reflexivity.
Qed.

End AguaLCheckModeProgram.
Print Assumptions AguaLCheckModeProgram.check_a_lookup.
Print Assumptions AguaLCheckModeProgram.cap_check_lookup.
Print Assumptions AguaLCheckModeProgram.at_check_a_body.
Print Assumptions AguaLCheckModeProgram.at_check_a_run.
