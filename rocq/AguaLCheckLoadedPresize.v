(** The actual presize_tables declaration in the inlined program contains
    three straight-line shift, smear and header-update blocks. In particular
    there is no recursive call inside that body. The caller resumes at
    intern_reserved_pins with its own depth and the updated heap. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64CompilerBin AguaL
  AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedCapacity AguaLCheckLoadedPins
  AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLConsPresize
  AguaLPow2AtLeast AguaLPresizeTables AguaLPresizeWords AguaLPresizeFrame
  AguaLPresizeEmpty AguaLPresizeLoaded AguaCheckerCapacityStage
  AguaCheckerInlinedPart041 AguaCheckerInlinedData AguaCheckerInlinedProgram
  X64CheckModeEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLModeDispatch
  AguaLCheckModeProgram AguaLCheckLoadedCapacity AguaLCheckLoadedPins
  AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLConsPresize
  AguaLPow2AtLeast AguaLPresizeTables AguaLPresizeWords AguaLPresizeFrame
  AguaLPresizeEmpty AguaLPresizeLoaded X64CheckModeEntry.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedPresize.

Definition inlineSmear shift :=
  Assign 3 (Binary BOr (Var 3) (Binary BShr (Var 3) (Const (W shift)))).
Definition smearBlock shifts :=
  fold_right (fun k tail => Seq (inlineSmear k) tail)
    (Seq (Assign 0 (Binary BAdd (Var 3) (Const (W 1)))) Skip) shifts.
Definition inlinePow shift :=
  Seq Skip (Seq (Seq (Assign 2 (Binary BShr (Len8 243) (Const (W shift)))) Skip)
    (Seq (Assign 3 (Binary BSub (Var 2) (Const (W 1))))
      (smearBlock [1;2;4;8;16;32]))).
Definition inlineGuard a :=
  CAnd (Compare Eq (Binary BAnd (Var 2) (Const (W 7))) (Const (W 0)))
  (CAnd (Compare Ule (Const (W 8)) (Var 2))
  (CAnd (Compare Ule (Var 2) (Const (W 1152921504606846976)))
  (CAnd (Compare Ule (Binary BAdd (Binary BMul (Var 2) (Const (W 2))) (Const (W 2)))
    (Len64T a (Const (W 0))))
    (Compare Eq (Ld64T a (Const (W 0)) (Const (W 0))) (Const (W 0)))))).
Definition inlineUpdate a :=
  Ite (inlineGuard a)
    (St64T a (Const (W 0)) (Const (W 0)) (Binary BSub (Var 2) (Const (W 8)))) Skip.
Definition inlineTable a :=
  Seq Skip (Seq (Seq (Assign 2 (Var 0)) Skip)
    (Seq (inlineUpdate a) (Seq (Assign 1 (Const (W 0))) Skip))).
Definition inlinePart shift a tail := Seq (inlinePow shift) (Seq (inlineTable a) tail).
Definition inlineBody :=
  inlinePart 6 5 (inlinePart 9 28 (inlinePart 10 30 (Return [Const (W 0)]))).

Lemma inlined_presize_definition :
  AguaCheckerInlinedFn1326 = FunDecl 0 4 inlineBody.
Proof. reflexivity. Qed.
Lemma presize_lookup :
  lookup AguaCheckerInlinedProgram "presize_tables" = Some AguaCheckerInlinedFn1326.
Proof. reflexivity. Qed.
Definition internTail := match afterPresize with Seq _ tail => tail | _ => Skip end.
Lemma intern_first_call :
  afterPresize = Seq (Call [2%nat] "intern_reserved_pins" []) internTail.
Proof. reflexivity. Qed.

Local Opaque W U evalBin evalCmp len8 len64 AguaCheckerInlinedFn1326
  AguaCheckerInlinedProgram AguaCheckerInlinedData0001 afterPresize presizeEntry.

(** A failed gate short-circuits before the load. When the gate passes,
    even the checked 64-bit load and store cannot signal OutOfBounds. *)
Lemma header_access m a n :
  presizeGate m a n = true ->
  bound (W 0) (words m (tier0 a)) = true /\
  ld64 m (tier0 a) (W 0) = Ok (getD (W 0) (words m (tier0 a)) 0).
Proof.
  intro Gate. unfold bound,ld64. rewrite presize_zero_unsigned.
  destruct (words m (tier0 a)) as [|x xs] eqn:Array.
  - assert (Fit : Z.of_nat (List.length (words m (tier0 a))) < wordModulus).
    { rewrite Array. change (0 < wordModulus). unfold wordModulus. lia. }
    destruct (presize_gate_layout m a n Fit Gate) as [Low [_ [_ Room]]].
    rewrite Array in Room. change (2 + 2 * U n <= 0) in Room. lia.
  - split; [apply Z.ltb_lt; cbn [List.length]; lia|reflexivity].
Qed.

Lemma inline_guard a s :
  evalC (inlineGuard a) s = Ok (presizeOK (heap s) a (locals s 2%nat)).
Proof.
  change (evalC (presizeCondition a) (setLoc s 0 (locals s 2%nat)) =
    Ok (presizeOK (heap s) a (locals s 2%nat))).
  rewrite presize_condition_form. cbn [heap locals setLoc Nat.eqb].
  unfold presizeOK. destruct (presizeGate (heap s) a (locals s 2%nat)) eqn:Gate.
  - rewrite (proj2 (header_access _ _ _ Gate)). reflexivity.
  - reflexivity.
Qed.

Local Opaque inlineGuard.
Lemma inline_update p k a s :
  step p k (inlineUpdate a) s =
  Ok (Normal, setHeap s (presizeMem (heap s) a (locals s 2%nat))).
Proof.
  unfold inlineUpdate. cbn [step]. rewrite inline_guard. unfold presizeMem.
  destruct (presizeOK (heap s) a (locals s 2%nat)) eqn:OK.
  - unfold presizeOK in OK. apply andb_true_iff in OK.
    cbn [bind step evalE]. rewrite presize_tier_zero, (proj1 (header_access _ _ _ (proj1 OK))).
    reflexivity.
  - destruct s. reflexivity.
Qed.

Lemma smear_block p k shifts s :
  exists t, step p k (smearBlock shifts) s = Ok (Normal,t) /\
    heap t = heap s /\
    locals t 0%nat = evalBin BAdd (fold_left smear shifts (locals s 3%nat)) (W 1).
Proof.
  revert s. induction shifts as [|x xs IH]; intro s.
  - cbn [smearBlock fold_right step evalE bind]. eexists. split; [reflexivity|].
    split; reflexivity.
  - exact (IH (setLoc s 3 (smear (locals s 3%nat) x))).
Qed.
Local Opaque smearBlock.

Lemma inline_pow p k shift s :
  exists t, step p k (inlinePow shift) s = Ok (Normal,t) /\
    heap t = heap s /\ locals t 0%nat = presizeAmount (heap s) 243 shift.
Proof.
  pose (n := evalBin BShr (len8 (heap s) 243) (W shift)).
  exact (smear_block p k [1;2;4;8;16;32]
    (setLoc (setLoc s 2 n) 3 (evalBin BSub n (W 1)))).
Qed.

Lemma inline_table_at p k s update m :
  let u := setLoc s 2 (locals s 0%nat) in
  step p k update u = Ok (Normal, setHeap u m) ->
  exists t, step p k (Seq Skip (Seq (Seq (Assign 2 (Var 0)) Skip)
    (Seq update (Seq (Assign 1 (Const (W 0))) Skip)))) s = Ok (Normal,t) /\ heap t = m.
Proof.
  cbn zeta. intro Store. cbn [step evalE bind]. rewrite Store.
  eexists. split; reflexivity.
Qed.

Local Opaque inlineUpdate presizeMem presizeAmount.
Lemma inline_table p k a s :
  exists t, step p k (inlineTable a) s = Ok (Normal,t) /\
    heap t = presizeMem (heap s) a (locals s 0%nat).
Proof.
  pose (u := setLoc s 2 (locals s 0%nat)).
  exact (inline_table_at p k s (inlineUpdate a) (presizeMem (heap s) a (locals s 0%nat))
    (inline_update p k a u)).
Qed.

Local Opaque inlinePow inlineTable.
Lemma inline_part p k shift a tail s :
  exists t, step p k (inlinePart shift a tail) s = step p k tail t /\
    heap t = presizeMem (heap s) a (presizeAmount (heap s) 243 shift).
Proof.
  destruct (inline_pow p k shift s) as [u [Pow [Heap Amount]]].
  destruct (inline_table p k a u) as [t [Table Update]].
  exists t. split.
  - unfold inlinePart. cbn [step]. rewrite Pow. cbn [bind step]. rewrite Table. reflexivity.
  - now rewrite Update, Heap, Amount.
Qed.

Theorem presize_body p k s :
  exists t, step p k (body AguaCheckerInlinedFn1326) s = Ok (Returned [W 0],t) /\
    heap t = presizeTablesMem (heap s) 243 5 28 30.
Proof.
  rewrite inlined_presize_definition. cbn [body]. unfold inlineBody.
  pose (finish := Return [Const (W 0)]).
  destruct (inline_part p k 6 5 (inlinePart 9 28 (inlinePart 10 30 finish)) s)
    as [u [App First]].
  destruct (inline_part p k 9 28 (inlinePart 10 30 finish) u) as [v [Lam Second]].
  destruct (inline_part p k 10 30 finish v) as [t [All Third]].
  exists t. split.
  - change (step p k (inlinePart 6 5 (inlinePart 9 28 (inlinePart 10 30 finish))) s =
      Ok (Returned [W 0],t)).
    rewrite App, Lam, All. reflexivity.
  - rewrite Third,Second,First, !presize_amount_mem. reflexivity.
Qed.

Lemma invoke_presize k s :
  invoke AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram (Datatypes.S k))
    "presize_tables" [] s =
  Ok ([W 0],State (presizeTablesMem (heap s) 243 5 28 30) (locals s)).
Proof.
  unfold invoke. rewrite presize_lookup, exec_unroll.
  destruct (presize_body AguaCheckerInlinedProgram (exec AguaCheckerInlinedProgram k)
    (State (heap s) (localsInit []))) as [t [Run Heap]].
  rewrite Run. cbn [bind retVal]. rewrite Heap. reflexivity.
Qed.

Definition presized input pins := presizeTablesMem (loaded input pins) 243 5 28 30.

Theorem run_loaded_presize input pins k :
  run AguaCheckerInlinedProgram (Datatypes.S k) "presize_tables" [] (loaded input pins) =
  Ok ([W 0],presized input pins).
Proof. unfold run. rewrite invoke_presize. reflexivity. Qed.

Theorem presized_frame input pins :
  HeaderFrame [tier0 5;tier0 28;tier0 30] (loaded input pins) (presized input pins).
Proof. apply presize_tables_header_frame. Qed.

Theorem presized_empty input pins a :
  In (CapacitySlot (tier0 a) true) checkerCapacitySlots ->
  EmptyConsMemory (presized input pins) a.
Proof.
  intro Member. unfold presized,loaded,initialHeap.
  eapply loaded_capacity_presized_empty; [exact Member|exact (loaded_capacities input pins)].
Qed.

Corollary presized_headers input pins :
  EmptyConsMemory (presized input pins) 5 /\ EmptyConsMemory (presized input pins) 28 /\
  EmptyConsMemory (presized input pins) 30.
Proof.
  split; [|split]; apply presized_empty.
  - apply nth_error_In with (n:=5%nat). reflexivity.
  - apply nth_error_In with (n:=28%nat). reflexivity.
  - apply nth_error_In with (n:=30%nat). reflexivity.
Qed.

Local Opaque loaded.
Definition internEntry input pins s :=
  setLoc (State (presized input pins) (locals (presizeEntry input pins s))) 2 (W 0).

Lemma intern_fields m s :
  U (locals s 5) = 21375 ->
  let t := setLoc (State m (locals s)) 2 (W 0) in
  heap t = m /\ locals t 2 = W 0 /\ U (locals t 5) = 21375.
Proof. intros Index t. split; [reflexivity|]. split; [reflexivity|exact Index]. Qed.

Lemma intern_entry_fields input pins s :
  heap (internEntry input pins s) = presized input pins /\
  locals (internEntry input pins s) 2 = W 0 /\ U (locals (internEntry input pins s) 5) = 21375.
Proof.
  exact (intern_fields (presized input pins) (presizeEntry input pins s)
    (proj2 (proj2 (presize_entry_fields input pins s)))).
Qed.

Definition internContinuation input pins s k :=
  mapResult firstResult (bodyResult
    (exec AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k))
      afterPresize (internEntry input pins s))).

Theorem presize_continuation input pins s k :
  presizeContinuation input pins s k = internContinuation input pins s k.
Proof.
  unfold presizeContinuation,presizeRest. rewrite exec_unroll.
  cbn [step evalArgs bind]. rewrite invoke_presize.
  rewrite (proj1 (presize_entry_fields input pins s)).
  reflexivity.
Qed.

Theorem after_presize b G sp ready input pins d s k :
  AtCheckA b G sp ready (loaded input pins) d s ->
  Z.of_nat (List.length pins) < wordModulus ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) =
  match pinDecision AguaCheckerInlinedData0001 pins (Datatypes.S (Datatypes.S k)) with
  | Some true => internContinuation input pins s k
  | Some false => Error (Aborted (W 0))
  | None => Error OutOfFuel
  end.
Proof.
  intros At Fit. rewrite (after_pins b G sp ready input pins d s k At Fit).
  now rewrite presize_continuation.
Qed.

Corollary equal_pins_intern b G sp ready input pins d s k extra :
  AtCheckA b G sp ready (loaded input pins) d s ->
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) =
  if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k)) then internContinuation input pins s k
  else Error OutOfFuel.
Proof.
  intros At Fit Match. rewrite (equal_pins_resume b G sp ready input pins d s k extra At Fit Match).
  now rewrite presize_continuation.
Qed.
End AguaLCheckLoadedPresize.
Print Assumptions AguaLCheckLoadedPresize.run_loaded_presize.
Print Assumptions AguaLCheckLoadedPresize.presized_frame.
Print Assumptions AguaLCheckLoadedPresize.presized_headers.
Print Assumptions AguaLCheckLoadedPresize.after_presize.
Print Assumptions AguaLCheckLoadedPresize.equal_pins_intern.
