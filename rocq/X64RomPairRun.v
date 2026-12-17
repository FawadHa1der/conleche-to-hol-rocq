(** Reuse the full linked compiler simulation at the returned cursor.
    The sibling traversal restarts at S abiFuelM. Its 16 stores, when
    complete, occupy source indices 55..70. Physical fuel still goes
    down by one at the intervening CALL and is never reset. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckerCallBytes X64RomNamesHead
  X64RomEqFrame X64RomNamesLoop X64RomNamesRemaining X64RomPairFrame X64RomPairBytes
  X64RomPairCall X64NstrPush X64CodeOverlay X64ExecutionBound X64NumericExecution
  X64InternalImage X64AbiMemRelHidden AguaL AguaLAbiLayout AguaLAbiBinaryCode
  AguaLCheckLoadedNames AguaLRomNameHistory AguaLRomPairSource
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract
  AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64CheckerCallBytes X64RomNamesHead
  X64RomEqFrame X64RomNamesLoop X64RomNamesRemaining X64RomPairFrame X64RomPairBytes
  X64RomPairCall X64NstrPush X64CodeOverlay X64ExecutionBound X64NumericExecution
  X64InternalImage X64AbiMemRelHidden AguaLAbiLayout AguaLAbiBinaryCode
  AguaLCheckLoadedNames AguaLRomNameHistory AguaLRomPairSource
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLStatementPost AguaLStatementContract.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomPairRun.
Local Opaque abiFuelM checkerTable nstrPushed.

Definition secondDepth := Datatypes.S abiFuelM.
Definition secondWalk d h := loopRun secondDepth (regs d RAX) 16 55 h.
Definition secondOriginal d h := originalNames secondDepth (regs d RAX) 16 55 h.
Definition SecondExit b G h d s final :=
  NamesExit b G secondDepth (regs d RAX) 16 55 h (machine s) (afterPair b) final.

Definition SourcePair input pins d h :=
  walkRest (nstrPushed input pins) = AguaL.Ok (regs d RAX,h) /\
  sourceRest (nstrPushed input pins) = AguaL.Ok ([regs d RAX],h) /\
  afterReturned input pins abiFuelM =
    finishReserved secondDepth (regs d RAX) h (secondWalk d h).

Lemma pair_source input pins d h :
  walkRest (nstrPushed input pins) = AguaL.Ok (regs d RAX,h) ->
  sourceRest (nstrPushed input pins) = AguaL.Ok ([regs d RAX],h) ->
  SourcePair input pins d h.
Proof.
  intros Walk Source. split; [exact Walk|]. split; [exact Source|].
  exact (pair_after_success input pins abiFuelM (regs d RAX) h Walk).
Qed.

Local Opaque loopRun.
Lemma depth_ok b G h d s :
  U (regs d R14) <= 4611686018427366514 -> SecondEntry b G h d s ->
  U (regs (machine s) R14) < Z.of_nat secondDepth.
Proof.
  intros Bound Entry. rewrite (entry_burn _ _ _ _ _ Entry).
  unfold secondDepth. rewrite Nat2Z.inj_succ, abi_fuel_binary.
  change (U (regs d R14) - 1 < 4611686018427387903). lia.
Qed.

Definition PairSuccess b G input pins h d s final :=
  let u := machine final in
  pc final = afterPair b /\ TPost G 0 (machine s) u /\
  Distance G u = 1073741712 /\ U (regs u R15) = Z.of_nat (tableAddress G) /\
  U (regs u R14) <= U (regs d R14) - 1 /\
  exists t es,
    MemRel G t (dmem u) /\
    secondWalk d h = AguaL.Ok (regs u RAX,t) /\
    secondOriginal d h = AguaL.Ok ([regs u RAX],t) /\
    afterReturned input pins abiFuelM =
      finishReserved secondDepth (regs d RAX) h (AguaL.Ok (regs u RAX,t)) /\
    History secondDepth 16 55 (regs d RAX) h es (AguaL.Ok (regs u RAX,t)) /\
    List.length es = 16%nat /\
    (forall j event, nth_error es j = Some event ->
      position event = (55+j)%nat /\ (55 <= position event <= 70)%nat /\
      secondDepth = (depth event + Datatypes.S j)%nat /\ ValidEvent event).

Definition PairStopped b G input pins h d s final :=
  GPost G (frameTop (machine s) 0) (machine s) (machine final) /\
  ((pc final = W (b + 1763547) /\
    exists e, secondWalk d h = AguaL.Error e /\ secondOriginal d h = AguaL.Error e /\
      afterReturned input pins abiFuelM = AguaL.Error e /\ PlainError e) \/
   (pc final = W (b + 1763554) /\
    let err := AguaL.Aborted (regs (machine final) RBX) in
    secondWalk d h = AguaL.Error err /\ secondOriginal d h = AguaL.Error err /\
    afterReturned input pins abiFuelM = AguaL.Error err) \/
   pc final = exhaustedPC b).

Lemma second_cases b G input pins h d s final :
  SourcePair input pins d h -> SecondEntry b G h d s -> SecondExit b G h d s final ->
  PairSuccess b G input pins h d s final \/ PairStopped b G input pins h d s final.
Proof.
  intros [_ [_ Source]] Entry [_ _ Hist Result].
  change (NamesOutcome b G (machine s) (afterPair b)
    (secondOriginal d h) (secondWalk d h) final) in Result.
  change (Accounted secondDepth 16 55 (regs d RAX) h (secondWalk d h)) in Hist.
  destruct Result as [[PC [Post [c [t [Walk [Original [Mem Cursor]]]]]]]|[Post Error]].
  - left. split; [exact PC|]. split; [exact Post|]. split.
    + pose proof (entry_space _ _ _ _ _ Entry) as Space.
      unfold Distance in Space |- *. rewrite (restored_top _ _ _ Post). lia.
    + split.
      * rewrite (tp_table Post). exact (rn_table _ _ _ _ _ _ _ _
          (entry_names _ _ _ _ _ Entry)).
      * split.
        -- rewrite <- (entry_burn _ _ _ _ _ Entry). exact (tp_fuel Post).
        -- destruct Hist as [es [Path [Bound [Complete At]]]].
           destruct (Complete c t Walk) as [Length _].
           rewrite Walk in Path, Source. exists t,es. split; [exact Mem|].
           rewrite Cursor. split; [exact Walk|]. split; [exact Original|].
           split; [exact Source|]. split; [exact Path|]. split; [exact Length|].
           intros j event Pick. destruct (At j event Pick) as [Index [Depth Read]].
           assert (J : (j < List.length es)%nat).
           { apply nth_error_Some. rewrite Pick. discriminate. }
           split; [exact Index|]. split; [lia|]. exact (conj Depth Read).
  - right. split; [exact Post|].
    destruct Error as [[PC [e [Walk [Original Plain]]]]|[[PC [Walk Original]]|PC]].
    + left. split; [exact PC|]. exists e. split; [exact Walk|]. split; [exact Original|].
      rewrite Walk, second_error in Source. exact (conj Source Plain).
    + right. left. split; [exact PC|]. split; [exact Walk|]. split; [exact Original|].
      rewrite Walk, second_error in Source. exact Source.
    + right. right. exact PC.
Qed.

Definition SecondRun b G input pins h d s steps bits final rest :=
  drive numericExecute steps s bits = Some (final,rest) /\
  SecondExit b G h d s final /\
  (PairSuccess b G input pins h d s final \/ PairStopped b G input pins h d s final).

Theorem run_second b G input pins h d s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  U (regs d R14) <= 4611686018427366514 ->
  SourcePair input pins d h -> SecondEntry b G h d s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\ SecondRun b G input pins h d s steps bits final rest.
Proof.
  intros Low High Layout Table Apart Fuel Source Entry.
  destruct (run_names_loop b G secondDepth (regs d RAX) 16 55 h s (afterPair b)
    Low High Layout Table (entry_image _ _ _ _ _ Entry) Apart
    ltac:(change (16 < 18446744073709551616); reflexivity)
    (depth_ok b G h d s Fuel Entry) (entry_names _ _ _ _ _ Entry)) as [limit Run].
  exists limit. intro bits.
  destruct (Run bits) as [steps [final [rest [Bound [Trace Exit]]]]].
  exists steps,final,rest. split; [exact Bound|]. split; [exact Trace|]. split; [exact Exit|].
  exact (second_cases b G input pins h d s final Source Entry Exit).
Qed.

End X64RomPairRun.
Print Assumptions X64RomPairRun.pair_source X64RomPairRun.depth_ok
  X64RomPairRun.second_cases X64RomPairRun.run_second.
