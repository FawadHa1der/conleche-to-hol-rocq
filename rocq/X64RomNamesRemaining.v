(** Re-enter at (cursor,count,index) = (12,50,2) with the physical
    counter left by the traversal tail. Neither a completed source
    traversal nor successful return of the compiler is assumed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound X64NumericExecution
  X64InternalImage X64InternalNstr X64AbiMemRelHidden X64InternEntryBytes X64CheckerCallBytes
  X64RomEqRun X64RomVectorMemory X64RomVectorTail X64RomNamesLoop
  AguaL AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaLCheckLoadedNames AguaLRomNameHistory AguaLAbiLayout AguaLAbiBinaryCode
  AguaCheckerSourceProgram AguaCheckerTable.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound X64NumericExecution
  X64InternalImage X64InternalNstr X64AbiMemRelHidden X64InternEntryBytes X64CheckerCallBytes
  X64RomEqRun X64RomVectorMemory X64RomVectorTail X64RomNamesLoop
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaLCheckLoadedNames AguaLRomNameHistory AguaLAbiLayout AguaLAbiBinaryCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomNamesRemaining.
Local Opaque abiFuelM abiFuel checkerTable AguaCheckerSourceProgram vectorHeap loopRun.

Definition sourceRest m :=
  AguaL.run AguaCheckerSourceProgram abiFuel "rom_names_to" [W 12;W 50;W 2] (vectorHeap m).
Definition walkRest m := loopRun abiFuelM (W 12) 50 2 (vectorHeap m).
Definition RemainingExit b G m z final :=
  NamesExit b G abiFuelM (W 12) 50 2 (vectorHeap m) (machine z) (afterRomNamesCall b) final.

Lemma source_fuel m : originalNames abiFuelM (W 12) 50 2 (vectorHeap m) = sourceRest m.
Proof. unfold originalNames. rewrite nstr_source_fuel. reflexivity. Qed.

Definition Success b G m z final :=
  let u := machine final in
  pc final = afterRomNamesCall b /\ TPost G 0 (machine z) u /\
  U (regs u RSP) - Z.of_nat (stackLow G) = 1073741712 /\
  U (regs u R15) = Z.of_nat (tableAddress G) /\
  U (regs u R14) <= 4611686018427366514 /\
  exists h es, MemRel G h (dmem u) /\
    walkRest m = AguaL.Ok (regs u RAX,h) /\
    sourceRest m = AguaL.Ok ([regs u RAX],h) /\
    History abiFuelM 50 2 (W 12) (vectorHeap m) es (AguaL.Ok (regs u RAX,h)) /\
    List.length es = 50%nat /\
    (forall j event, nth_error es j = Some event ->
      position event = (2+j)%nat /\ (2 <= position event <= 51)%nat /\
      abiFuelM = (depth event + Datatypes.S j)%nat /\ ValidEvent event).

Definition Stopped b G m z final :=
  GPost G (frameTop (machine z) 0) (machine z) (machine final) /\
    ((pc final = W (b + 1763547) /\
       exists e, walkRest m = AguaL.Error e /\ sourceRest m = AguaL.Error e /\ PlainError e) \/
     (pc final = W (b + 1763554) /\
       walkRest m = AguaL.Error (AguaL.Aborted (regs (machine final) RBX)) /\
       sourceRest m = AguaL.Error (AguaL.Aborted (regs (machine final) RBX))) \/
     pc final = exhaustedPC b).

Lemma remaining_cases b G m z final :
  U (regs (machine z) RSP) - Z.of_nat (stackLow G) = 1073741704 ->
  U (regs (machine z) R15) = Z.of_nat (tableAddress G) ->
  U (regs (machine z) R14) <= 4611686018427366514 ->
  RemainingExit b G m z final -> Success b G m z final \/ Stopped b G m z final.
Proof.
  intros Space Base Fuel [_ _ HistoryProof Result].
  rewrite source_fuel in Result.
  destruct Result as [[PC [Post [c [h [Walk [Source [Mem Cursor]]]]]]]|Error].
  - left. split; [exact PC|]. split; [exact Post|]. split.
    + pose proof (tp_stack Post) as Stack. unfold frameTop in Stack.
      pose proof (U_range (regs (machine z) RSP)).
      pose proof (U_range (regs (machine final) RSP)). lia.
    + split; [rewrite (tp_table Post); exact Base|].
      split; [exact (Z.le_trans _ _ _ (tp_fuel Post) Fuel)|].
      destruct HistoryProof as [es [Path [Bound [Complete At]]]].
      destruct (Complete c h Walk) as [Length _].
      rewrite Walk in Path. exists h,es. split; [exact Mem|].
      rewrite Cursor. split; [exact Walk|]. split; [exact Source|].
      split; [exact Path|]. split; [exact Length|].
      intros j event Pick. destruct (At j event Pick) as [Index [Depth Read]].
      assert (J : (j < List.length es)%nat).
      { apply nth_error_Some. rewrite Pick. discriminate. }
      split; [exact Index|]. split; [lia|]. exact (conj Depth Read).
  - right. exact Error.
Qed.

Definition Remaining b G m d ticks z :=
  (ticks = 7%nat /\ U (regs d R14) = 0 /\ pc z = exhaustedPC b) \/
  (ticks = 9%nat /\ 0 < U (regs d R14) /\
    U (regs (machine z) R14) < Z.of_nat abiFuelM /\
    exists bound, forall bits, exists steps final rest,
      (steps <= bound)%nat /\
      drive numericExecute steps z bits = Some (final,rest) /\
      RemainingExit b G m z final /\
      (Success b G m z final \/ Stopped b G m z final)).

Theorem run_remaining b G m v out ticks z :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  RomEqResult b G m v out -> TailResult b G m (machine out) ticks z ->
  Remaining b G m (machine out) ticks z.
Proof.
  intros Low High Layout Table Apart Eq Tail.
  destruct (tr_branch _ _ _ _ _ _ Tail) as [[Ticks [Zero [PC _]]]|[Ticks [Pos [Burn [Space Entry]]]]].
  - left. exact (conj Ticks (conj Zero PC)).
  - right. split; [exact Ticks|]. split; [exact Pos|].
    assert (Fuel : U (regs (machine z) R14) <= 4611686018427366514).
    { rewrite Burn. pose proof (eq_fuel _ _ _ _ _ Eq). lia. }
    assert (Enough : U (regs (machine z) R14) < Z.of_nat abiFuelM).
    { rewrite abi_fuel_binary. change (U (regs (machine z) R14) < 4611686018427387902). lia. }
    split; [exact Enough|].
    destruct (run_names_loop b G abiFuelM (W 12) 50 2 (vectorHeap m) z (afterRomNamesCall b)
      Low High Layout Table (tr_image _ _ _ _ _ _ Tail) Apart
      ltac:(change (50 < 18446744073709551616); reflexivity) Enough Entry) as [bound Run].
    exists bound. intro bits.
    destruct (Run bits) as [steps [final [rest [Bound [Trace Exit]]]]].
    exists steps,final,rest. split; [exact Bound|]. split; [exact Trace|]. split; [exact Exit|].
    exact (remaining_cases b G m z final Space (tr_table _ _ _ _ _ _ Tail) Fuel Exit).
Qed.

End X64RomNamesRemaining.
Print Assumptions X64RomNamesRemaining.remaining_cases X64RomNamesRemaining.run_remaining.
