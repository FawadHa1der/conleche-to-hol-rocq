(** The original nstr_find has a variable renaming distinct from the
    nullary case. Its Lemire home index is 2. The first checked load
    returns the empty marker, before any call of nstr_match. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaSlots AguaLArenaStringFindCode AguaLArenaStringInternCode
  AguaCheckerSourceProgram AguaCheckerSourcePart038
  X64RomCommitSource X64InternalNstr X64NstrHash X64NstrReads.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaSlots AguaLArenaStringFindCode AguaLArenaStringInternCode
  X64RomCommitSource X64InternalNstr X64NstrHash X64NstrReads.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NstrFind.

Definition findDecl := exactStringFind "nstr_match".
Lemma find_lookup : lookup AguaCheckerSourceProgram "nstr_find" = Some findDecl.
Proof.
  change (lookup AguaCheckerSourceProgram "nstr_find" = Some AguaCheckerSourceFn1220).
  reflexivity.
Qed.

Definition probeHead :=
  Seq (Assign 5 (Binary BAdd (Ld64T 36 (Var 0) (Const (W 0))) (Const (W 8))))
    (Seq (Assign 13 (Ld64T 36 (Var 0) (Const (W 1))))
      (Seq (Assign 12 (Binary BAdd (Var 13) (Const (W 2))))
        (Seq (Assign 9 (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)))
          (Assign 6 (Binary BMulHi
            (Binary BXor (Binary BMul (Var 4) (Const golden))
              (Binary BShr (Binary BMul (Var 4) (Const golden)) (Const (W 32))))
            (Var 5)))))).
Definition probeLoad :=
  Seq (Assign 13 (Binary BAdd (Var 12) (Binary BMul (Var 6) (Const (W 2)))))
    (Seq (Assign 8 (Ld64T 36 (Var 0) (Var 13)))
      (Seq (Ite (Compare Ule (Var 8) (Var 9))
        (Return [Const (W 0);Const (W 0);Var 6;Var 7]) Skip)
        (Assign 8 (Binary BSub (Var 8) (Var 9))))).
Definition occupied :=
  match body findDecl with
  | Seq _ (Seq _ (Seq (While _ (Seq _ tail)) _)) => tail
  | _ => Skip
  end.
Lemma find_shape :
  body findDecl = Seq probeHead (Seq (Assign 11 (Var 4))
    (Seq (While (Compare Ult (Var 7) (Var 5)) (Seq probeLoad occupied))
      (Stop (Const (W 0))))).
Proof. reflexivity. Qed.

Definition probeArgs := [W 0;W 0;W 0;W 2;nstrEq].
Definition probeStart m := State m (localsInit probeArgs).
Definition afterHead s :=
  setLoc (setLoc (setLoc (setLoc (setLoc s 5 (W 8)) 13 (W 0)) 12 (W 2))
    9 (mul (W 0) (locals s 0))) 6 (home (locals s 4) (W 8)).
Definition ready m := setLoc (afterHead (probeStart m)) 11 nstrEq.
Definition probeIndex s := add (locals s 12) (mul (locals s 6) (W 2)).
Definition probed s := setLoc (setLoc s 13 (probeIndex s)) 8 (W 0).

Lemma nstr_home : home nstrEq (W 8) = W 2.
Proof. vm_compute. reflexivity. Qed.
Lemma ready_slot m : locals (ready m) 6 = W 2.
Proof. exact nstr_home. Qed.
Lemma ready_index m : probeIndex (ready m) = W 6.
Proof.
  unfold probeIndex. rewrite ready_slot.
  change (add (W 2) (mul (W 2) (W 2)) = W 6). reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram abiFuelM nstrEq ld64 advancedHeap occupied.
Lemma probe_head p k s :
  ld64 (heap s) (tierA 36 (locals s 0)) (W 0) = Ok (W 0) ->
  ld64 (heap s) (tierA 36 (locals s 0)) (W 1) = Ok (W 0) ->
  ld64 (heap s) (tier0 1) (W 62) = Ok (W 0) ->
  step p k probeHead s = Ok (Normal,afterHead s).
Proof.
  intros Header Offset Generation. unfold probeHead. cbn [step evalE bind].
  rewrite Header. cbn [step evalE bind setLoc heap locals Nat.eqb].
  rewrite Offset. cbn [step evalE bind setLoc heap locals Nat.eqb].
  rewrite Generation. reflexivity.
Qed.

Lemma probe_empty p k s :
  ld64 (heap s) (tierA 36 (locals s 0)) (probeIndex s) = Ok (W 0) ->
  locals s 9 = W 0 ->
  step p k probeLoad s =
    Ok (Returned [W 0;W 0;locals s 6;locals s 7],probed s).
Proof.
  intros Slot Generation. unfold probeLoad.
  cbn [step evalE bind evalBin setLoc heap locals Nat.eqb]. fold (probeIndex s).
  rewrite Slot. cbn [step evalC evalE bind setLoc heap locals Nat.eqb].
  rewrite Generation. reflexivity.
Qed.

Definition miss := [W 0;W 0;W 2;W 0].
Local Opaque probeHead probeLoad.
Lemma probe_body p k input pins :
  let m := advancedHeap input pins in
  step p k (body findDecl) (probeStart m) = Ok (Returned miss,probed (ready m)).
Proof.
  intro m. destruct (find_reads input pins) as [Header [Offset [Generation Slot]]].
  assert (Read : ld64 (heap (ready m)) (tierA 36 (locals (ready m) 0))
      (probeIndex (ready m)) = Ok (W 0)).
  { rewrite ready_index. exact Slot. }
  pose proof (probe_empty p k (ready m) Read eq_refl) as Empty.
  rewrite ready_slot in Empty.
  assert (Enter : evalC (Compare Ult (Var 7) (Var 5)) (ready m) = Ok true)
    by reflexivity.
  (* Keep the state abstract until the guard and first load have both
     been used. The generated assignment writes [locals ... 4] to 11. *)
  assert (First : forall s t,
    evalC (Compare Ult (Var 7) (Var 5)) s = Ok true ->
    step p k probeLoad s = Ok (Returned miss,t) ->
    step p k (Seq (While (Compare Ult (Var 7) (Var 5)) (Seq probeLoad occupied))
      (Stop (Const (W 0)))) s = Ok (Returned miss,t)).
  { intros s t Test Load. cbn [step]. rewrite Test. cbn [bind step].
    rewrite Load. reflexivity. }
  rewrite find_shape. cbn [step].
  rewrite (probe_head p k (probeStart m) Header Offset Generation).
  exact (First (ready m) (probed (ready m)) Enter Empty).
Qed.

Theorem invoke_find input pins k loc :
  let m := advancedHeap input pins in
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S k))
    "nstr_find" probeArgs (State m loc) = Ok (miss,State m loc).
Proof.
  cbn zeta. unfold invoke. rewrite find_lookup, exec_unroll.
  cbn [heap]. fold (probeStart (advancedHeap input pins)).
  rewrite probe_body. reflexivity.
Qed.

Definition probeDone m := setLocs (hashDone m) [5%nat;6%nat;7%nat;8%nat] miss.
Definition pushTail := Seq (stringPushCall "nstr_push" (W 0)) (stringReturn (W 67108864)).

Lemma first_find input pins :
  let m := advancedHeap input pins in
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    (stringFindCall "nstr_find" (W 0)) (hashDone m) = Ok (Normal,probeDone m).
Proof.
  intro m. destruct nstr_fuel as [k Fuel]. rewrite Fuel.
  pose proof (invoke_find input pins (Datatypes.S (Datatypes.S k))
    (locals (hashDone m))) as Call.
  change (invoke AguaCheckerSourceProgram
    (exec AguaCheckerSourceProgram (Datatypes.S (Datatypes.S (Datatypes.S k))))
    "nstr_find" [W 0;locals (hashDone m) 0;locals (hashDone m) 1;
      locals (hashDone m) 2;locals (hashDone m) 3] (hashDone m) =
      Ok (miss,hashDone m)) in Call.
  unfold stringFindCall. cbn [step evalArgs evalE bind]. rewrite Call. reflexivity.
Qed.

Lemma probe_closed input pins :
  evalC stringOpen (probeDone (advancedHeap input pins)) = Ok false.
Proof.
  change (bind (ld64 (advancedHeap input pins) (tier0 1) (W 1))
    (fun a => Ok (evalCmp Ne a (W 0))) = Ok false).
  rewrite scratch_closed. reflexivity.
Qed.
Lemma probe_miss p k m :
  step p k (stringHit (W 67108864)) (probeDone m) = Ok (Normal,probeDone m).
Proof. reflexivity. Qed.

Local Opaque stringFindCall stringPushCall stringScratch stringOpen stringHit.
Theorem nstr_after_miss input pins :
  nstrRun input pins = sourceResult
    (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
      pushTail (probeDone (advancedHeap input pins))).
Proof.
  rewrite nstr_after_hash. unfold nstrTail, stringInternTail. cbn [step].
  rewrite (first_find input pins). cbn [bind step].
  rewrite probe_miss. cbn [bind step]. rewrite probe_closed. reflexivity.
Qed.
End X64NstrFind.
Print Assumptions X64NstrFind.nstr_home
  X64NstrFind.probe_body
  X64NstrFind.invoke_find
  X64NstrFind.nstr_after_miss.
