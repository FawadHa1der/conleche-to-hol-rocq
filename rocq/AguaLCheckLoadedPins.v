(** Exact inlined pin check in check_a.  Unlike the separate pb_check,
    this code uses local 5, performs four initial writes and falls through
    to presize_tables in the caller's frame.  A positive result establishes
    the ROM prefix only.  Bytes following that prefix remain unrestricted. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64CompilerBin AguaL AguaLPinPrefix
  AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedCapacity
  AguaCheckerSourceData AguaCheckerInlinedData AguaCheckerInlinedProgram
  X64CheckModeEntry.
Import ListNotations X64Words X64CompilerBin AguaL AguaLPinPrefix
  AguaLModeDispatch AguaLCheckModeProgram AguaLCheckLoadedCapacity X64CheckModeEntry.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLCheckLoadedPins.

Definition reset5 := Assign 5 (Const (W 0)).
Definition init5 := Seq reset5 (Seq reset5 (Seq reset5 (Seq reset5 Skip))).
Definition below n := Compare Ult (Var 5) (Const (W n)).
Definition different data := Compare Ne (Ld8 244 (Var 5)) (Ldc data (Var 5)).
Definition pinAbort := Stop (Const (W 0)).
Definition pinWhile n data := While (below n)
  (Seq (Ite (different data) pinAbort Skip)
    (Assign 5 (Binary BAdd (Var 5) (Const (W 1))))).
Definition tooShort n := Compare Ult (Len8 244) (Const (W n)).
Definition inlinePins n data :=
  Seq init5 (Seq Skip (Ite (tooShort n) pinAbort
    (Seq Skip (Seq (pinWhile n data) (Seq (Assign 2 (Const (W 0))) Skip))))).
Definition afterPresize :=
  match checkARest with Seq _ (Seq _ rest) => rest | _ => Skip end.
Definition presizeRest := Seq (Call [2%nat] "presize_tables" []) afterPresize.

Lemma check_a_pins :
  checkARest = Seq (inlinePins 21375 AguaCheckerInlinedData0001) presizeRest.
Proof. reflexivity. Qed.
Lemma same_pin_rom : AguaCheckerInlinedData0001 = AguaCheckerSourceData0006.
Proof. reflexivity. Qed.
Lemma pin_rom_size : Z.of_nat (List.length AguaCheckerInlinedData0001) = 21375.
Proof. vm_compute; reflexivity. Qed.
Local Opaque checkARest presizeRest AguaCheckerInlinedData0001
  AguaCheckerSourceData0006 AguaCheckerInlinedProgram.

(** Compare the remaining ROM with a suffix of the supplied pin bytes.
    None denotes exhausted fuel. The final false loop test also needs fuel. *)
Fixpoint comparePins (rom xs : list byte) (fuel : nat) {struct rom} : option bool :=
  match fuel with
  | O => None
  | Datatypes.S f =>
    match rom with
    | [] => Some true
    | b :: bs =>
      match xs with
      | [] => Some false
      | x :: tail => if eqb (W (UB x)) (W (UB b)) then comparePins bs tail f
                     else Some false
      end
    end
  end.

Definition pinDecision (rom xs : list byte) (fuel : nat) :=
  if (List.length xs <? List.length rom)%nat then Some false
  else comparePins rom xs fuel.

Lemma decision_short rom xs f : (List.length xs < List.length rom)%nat ->
  pinDecision rom xs f = Some false.
Proof. intro Short. unfold pinDecision. rewrite (proj2 (Nat.ltb_lt _ _) Short). reflexivity. Qed.

Lemma decision_prefix rom extra f :
  pinDecision rom (rom ++ extra) f =
    if (List.length rom <? f)%nat then Some true else None.
Proof.
  unfold pinDecision. rewrite List.length_app.
  rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_add_r (List.length rom) (List.length extra))).
  revert f. induction rom as [|b bs IH]; intros [|f]; try reflexivity.
  cbn [comparePins List.app]. rewrite eqb_refl. exact (IH f).
Qed.

Lemma decision_mismatch rom xs f :
  (List.length rom < f)%nat -> (~ exists extra, xs = rom ++ extra) ->
  pinDecision rom xs f = Some false.
Proof.
  unfold pinDecision. destruct (List.length xs <? List.length rom)%nat; [intros _ _; reflexivity|].
  revert xs f. induction rom as [|b bs IH]; intros xs f Enough Bad.
  - exfalso. apply Bad. exists xs. reflexivity.
  - destruct f as [|f]; [lia|]. destruct xs as [|x tail]; [reflexivity|].
    cbn [comparePins]. destruct (eqb (W (UB x)) (W (UB b))) eqn:Same; [|reflexivity].
    apply eqb_spec in Same. apply byte_word_injective in Same. subst x.
    apply IH; [cbn [List.length] in Enough; lia|].
    intros [extra Rest]. apply Bad. exists extra. now rewrite Rest.
Qed.

Definition clear5 s := setLoc s 5 (W 0).
Definition start5 s := clear5 (clear5 (clear5 (clear5 s))).
Definition bump s := setLoc s 5 (add (locals s 5) (W 1)).
Fixpoint advanced (rom : list byte) (s : state) : state :=
  match rom with [] => s | _ :: bs => advanced bs (bump s) end.

Lemma advanced_heap rom s : heap (advanced rom s) = heap s.
Proof.
  revert s. induction rom as [|b bs IH]; intro s; [reflexivity|].
  cbn [advanced]. rewrite IH. reflexivity.
Qed.

Lemma advanced_index rom s :
  U (locals s 5) + Z.of_nat (List.length rom) < wordModulus ->
  U (locals (advanced rom s) 5) = U (locals s 5) + Z.of_nat (List.length rom).
Proof.
  revert s. induction rom as [|b bs IH]; intro s.
  - cbn [advanced List.length]. intros _. now rewrite Z.add_0_r.
  - cbn [advanced List.length]. rewrite Nat2Z.inj_succ. intro Bound.
    assert (Next : U (locals (bump s) 5) = U (locals s 5) + 1).
    { change (U (add (locals s 5) (W 1)) = U (locals s 5) + 1).
      apply pin_next_unsigned with (limit:=U (locals s 5) + Z.succ (Z.of_nat (List.length bs))); lia. }
    rewrite IH, Next; [lia|rewrite Next; lia].
Qed.

Lemma inline_below n s : 0 <= n < wordModulus ->
  evalC (below n) s = Ok (U (locals s 5) <? n).
Proof. intro Fit. unfold below. cbn [evalC evalE evalCmp bind]. rewrite U_W,Z.mod_small; [reflexivity|exact Fit]. Qed.

Lemma inline_compare data s x b :
  getZ (bytes (heap s) 244) (U (locals s 5)) = Some x ->
  getZ data (U (locals s 5)) = Some b ->
  evalC (different data) s = Ok (negb (eqb (W (UB x)) (W (UB b)))).
Proof.
  intros Pin ROM. unfold different. cbn [evalC evalE bind].
  unfold ld8, ldc, mapResult, checked, bind. now rewrite Pin, ROM.
Qed.

Lemma pin_iteration p f n data s x b :
  0 <= n < wordModulus -> U (locals s 5) < n ->
  getZ (bytes (heap s) 244) (U (locals s 5)) = Some x ->
  getZ data (U (locals s 5)) = Some b ->
  exec p (Datatypes.S f) (pinWhile n data) s =
    if eqb (W (UB x)) (W (UB b)) then exec p f (pinWhile n data) (bump s)
    else Error (Aborted (W 0)).
Proof.
  intros Fit Inside Pin ROM. rewrite exec_unroll. unfold pinWhile at 1. cbn [step].
  rewrite (inline_below n s Fit), (proj2 (Z.ltb_lt _ _) Inside).
  cbn [bind]. rewrite (inline_compare data s x b Pin ROM).
  destruct (eqb (W (UB x)) (W (UB b))); reflexivity.
Qed.

Lemma suffix_read (data : list byte) i x xs : skipn i data = x :: xs ->
  getZ data (Z.of_nat i) = Some x /\ skipn (Datatypes.S i) data = xs.
Proof.
  intro At. split.
  - rewrite getZ_nat, <- hd_error_skipn, At. reflexivity.
  - change (skipn (1+i) data = xs). rewrite <- skipn_skipn, At. reflexivity.
Qed.

Definition scanResult (rom : list byte) s (answer : option bool) :=
  match answer with
  | Some true => Ok (Normal,advanced rom s)
  | Some false => Error (Aborted (W 0))
  | None => Error OutOfFuel
  end.

(** Offset i is the local 5 cursor. Long ensures both byte reads succeed
    before the interpreter branches on the actual loaded byte values. *)
Lemma scan_exec p n data : 0 <= n < wordModulus ->
  forall rom xs f s i,
    (List.length rom <= List.length xs)%nat ->
    U (locals s 5) = Z.of_nat i ->
    U (locals s 5) + Z.of_nat (List.length rom) = n ->
    skipn i (bytes (heap s) 244) = xs -> skipn i data = rom ->
    exec p f (pinWhile n data) s = scanResult rom s (comparePins rom xs f).
Proof.
  intro Fit. induction rom as [|b bs IH]; intros xs [|f] s i Long Index Limit Pin ROM;
    try reflexivity.
  - cbn [List.length] in Limit. rewrite Z.add_0_r in Limit.
    rewrite exec_unroll. unfold pinWhile. cbn [step].
    rewrite (inline_below n s Fit), Limit, Z.ltb_irrefl. reflexivity.
  - destruct xs as [|x tail]; cbn [List.length] in Long; [lia|].
    cbn [List.length] in Limit. rewrite Nat2Z.inj_succ in Limit.
    assert (Inside : U (locals s 5) < n) by lia.
    destruct (suffix_read _ i _ _ Pin) as [Input NextPin].
    destruct (suffix_read _ i _ _ ROM) as [Data NextROM].
    rewrite <- Index in Input, Data.
    rewrite (pin_iteration p f n data s x b Fit Inside Input Data).
    cbn [comparePins]. destruct (eqb (W (UB x)) (W (UB b))); [|reflexivity].
    assert (Next : U (locals (bump s) 5) = U (locals s 5) + 1).
    { change (U (add (locals s 5) (W 1)) = U (locals s 5) + 1).
      apply pin_next_unsigned with (limit:=n); [exact (proj2 Fit)|exact Inside]. }
    rewrite (IH tail f (bump s) (Datatypes.S i)).
    + destruct (comparePins bs tail f) as [[]|]; reflexivity.
    + lia.
    + rewrite Next, Nat2Z.inj_succ. lia.
    + rewrite Next. lia.
    + exact NextPin.
    + exact NextROM.
Qed.

Lemma size_test n s : 0 <= n < wordModulus ->
  Z.of_nat (List.length (bytes (heap s) 244)) < wordModulus ->
  evalC (tooShort n) s = Ok (Z.of_nat (List.length (bytes (heap s) 244)) <? n).
Proof.
  intros Fit Size. unfold tooShort. cbn [evalC evalE bind evalCmp].
  unfold len8. rewrite !U_W. rewrite !Z.mod_small by lia. reflexivity.
Qed.

Definition loopResume p f tail (r : result (signal * state)) :=
  match r with
  | Ok (Normal,t) => exec p (Datatypes.S f) tail (setLoc t 2 (W 0))
  | Ok (sig,t) => Ok (sig,t)
  | Error e => Error e
  end.

Local Opaque pinWhile.
Lemma pin_head p f n data tail s :
  exec p (Datatypes.S f) (Seq (inlinePins n data) tail) s =
    bind (evalC (tooShort n) (start5 s)) (fun short =>
      if short then Error (Aborted (W 0))
      else loopResume p f tail (exec p (Datatypes.S f) (pinWhile n data) (start5 s))).
Proof.
  unfold inlinePins, init5, reset5, start5, clear5.
  cbn [exec step evalE bind].
  destruct (evalC (tooShort n)
    (setLoc (setLoc (setLoc (setLoc s 5 (W 0)) 5 (W 0)) 5 (W 0)) 5 (W 0)))
    as [[]|e]; try reflexivity.
  destruct (step p (exec p f) (pinWhile n data)
    (setLoc (setLoc (setLoc (setLoc s 5 (W 0)) 5 (W 0)) 5 (W 0)) 5 (W 0)))
    as [[sig t]|e]; [destruct sig|]; reflexivity.
Qed.

Definition pinsDone data s := setLoc (advanced data (start5 s)) 2 (W 0).

Theorem pins_exec p f n data tail s :
  Z.of_nat (List.length data) = n -> n < wordModulus ->
  Z.of_nat (List.length (bytes (heap s) 244)) < wordModulus ->
  exec p (Datatypes.S f) (Seq (inlinePins n data) tail) s =
    match pinDecision data (bytes (heap s) 244) (Datatypes.S f) with
    | Some true => exec p (Datatypes.S f) tail (pinsDone data s)
    | Some false => Error (Aborted (W 0))
    | None => Error OutOfFuel
    end.
Proof.
  intros Size Fit Bound. assert (Range : 0 <= n < wordModulus) by lia.
  rewrite pin_head, (size_test n (start5 s) Range Bound).
  change (heap (start5 s)) with (heap s). unfold pinDecision.
  destruct (List.length (bytes (heap s) 244) <? List.length data)%nat eqn:Short.
  - apply Nat.ltb_lt in Short. rewrite (proj2 (Z.ltb_lt (Z.of_nat (List.length (bytes (heap s) 244))) n) ltac:(lia)). reflexivity.
  - apply Nat.ltb_ge in Short. rewrite (proj2 (Z.ltb_ge (Z.of_nat (List.length (bytes (heap s) 244))) n) ltac:(lia)).
    cbn [bind].
    assert (Index : U (locals (start5 s) 5) = Z.of_nat 0) by reflexivity.
    assert (Limit : U (locals (start5 s) 5) + Z.of_nat (List.length data) = n).
    { rewrite Index. exact Size. }
    rewrite (scan_exec p n data Range data (bytes (heap s) 244) (Datatypes.S f)
       (start5 s) O Short Index Limit eq_refl eq_refl).
    destruct (comparePins data (bytes (heap s) 244) (Datatypes.S f)) as [[]|]; reflexivity.
Qed.

Definition pinsEntry input pins s :=
  setLoc (State (loaded input pins) (localsInit [X64.regs (X64.machine s) X64.RDI])) 2 (W 0).

Lemma pinsEntry_bytes input pins s : bytes (heap (pinsEntry input pins s)) 244 = pins.
Proof. reflexivity. Qed.

Definition presizeEntry input pins s :=
  pinsDone AguaCheckerInlinedData0001 (pinsEntry input pins s).

Lemma pins_done_fields data s :
  Z.of_nat (List.length data) = 21375 ->
  heap (pinsDone data s) = heap s /\
  locals (pinsDone data s) 2 = W 0 /\ U (locals (pinsDone data s) 5) = 21375.
Proof.
  intro Size. unfold pinsDone. split.
  - cbn [heap setLoc]. rewrite advanced_heap. reflexivity.
  - split; [reflexivity|].
    change (U (locals (advanced data (start5 s)) 5) = 21375).
    rewrite advanced_index.
    + rewrite Size. reflexivity.
    + rewrite Size. change (0 + 21375 < wordModulus). unfold wordModulus. lia.
Qed.

Lemma presize_entry_fields input pins s :
  heap (presizeEntry input pins s) = loaded input pins /\
  locals (presizeEntry input pins s) 2 = W 0 /\
  U (locals (presizeEntry input pins s) 5) = 21375.
Proof.
  exact (pins_done_fields _ (pinsEntry input pins s) pin_rom_size).
Qed.

Definition presizeContinuation input pins s k :=
  mapResult firstResult
    (bodyResult (exec AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k))
      presizeRest (presizeEntry input pins s))).

(** No success or minimum loop fuel is assumed.  Once cap_check has returned,
    short input and observed mismatches abort. A pending comparison or final
    loop test can still exhaust fuel. A match resumes at the caller depth. *)
Theorem after_pins b G sp ready input pins d s k :
  AtCheckA b G sp ready (loaded input pins) d s ->
  Z.of_nat (List.length pins) < wordModulus ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) =
  match pinDecision AguaCheckerInlinedData0001 pins (Datatypes.S (Datatypes.S k)) with
  | Some true => presizeContinuation input pins s k
  | Some false => Error (Aborted (W 0))
  | None => Error OutOfFuel
  end.
Proof.
  intros At Fit. rewrite (after_capacity b G sp ready input pins d s k At).
  fold (pinsEntry input pins s). rewrite check_a_pins.
  assert (Bound : Z.of_nat (List.length (bytes (heap (pinsEntry input pins s)) 244))
                  < wordModulus) by (rewrite pinsEntry_bytes; exact Fit).
  rewrite (pins_exec AguaCheckerInlinedProgram (Datatypes.S k) 21375
    AguaCheckerInlinedData0001 presizeRest (pinsEntry input pins s) pin_rom_size
    ltac:(unfold wordModulus; lia) Bound), pinsEntry_bytes.
  destruct (pinDecision AguaCheckerInlinedData0001 pins (Datatypes.S (Datatypes.S k)))
    as [[]|]; reflexivity.
Qed.

Corollary short_pins_abort b G sp ready input pins d s k :
  AtCheckA b G sp ready (loaded input pins) d s ->
  Z.of_nat (List.length pins) < 21375 ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) = Error (Aborted (W 0)).
Proof.
  intros At Short. rewrite (after_pins b G sp ready input pins d s k At
      ltac:(unfold wordModulus; lia)).
  rewrite decision_short; [reflexivity|pose proof pin_rom_size; lia].
Qed.

Corollary wrong_pins_abort b G sp ready input pins d s k :
  AtCheckA b G sp ready (loaded input pins) d s ->
  Z.of_nat (List.length pins) < wordModulus ->
  21375 < Z.of_nat (Datatypes.S (Datatypes.S k)) ->
  (~ exists extra, pins = AguaCheckerInlinedData0001 ++ extra) ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) = Error (Aborted (W 0)).
Proof.
  intros At Fit Enough Bad. rewrite (after_pins b G sp ready input pins d s k At Fit).
  rewrite decision_mismatch; [reflexivity|pose proof pin_rom_size; lia|exact Bad].
Qed.

Corollary equal_pins_resume b G sp ready input pins d s k extra :
  AtCheckA b G sp ready (loaded input pins) d s ->
  Z.of_nat (List.length pins) < wordModulus ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "check" [] (loaded input pins) =
    if 21375 <? Z.of_nat (Datatypes.S (Datatypes.S k)) then presizeContinuation input pins s k
    else Error OutOfFuel.
Proof.
  intros At Fit Match. rewrite (after_pins b G sp ready input pins d s k At Fit).
  subst pins. rewrite decision_prefix.
  destruct (List.length AguaCheckerInlinedData0001 <? Datatypes.S (Datatypes.S k))%nat eqn:Fuel;
    destruct (21375 <? Z.of_nat (Datatypes.S (Datatypes.S k))) eqn:Count; try reflexivity.
  - apply Nat.ltb_lt in Fuel. apply Z.ltb_ge in Count. pose proof pin_rom_size. lia.
  - apply Nat.ltb_ge in Fuel. apply Z.ltb_lt in Count. pose proof pin_rom_size. lia.
Qed.

End AguaLCheckLoadedPins.
Print Assumptions AguaLCheckLoadedPins.same_pin_rom.
Print Assumptions AguaLCheckLoadedPins.presize_entry_fields.
Print Assumptions AguaLCheckLoadedPins.after_pins.
Print Assumptions AguaLCheckLoadedPins.short_pins_abort.
Print Assumptions AguaLCheckLoadedPins.wrong_pins_abort.
Print Assumptions AguaLCheckLoadedPins.equal_pins_resume.
