(** Reuse the original push-prefix specifications at tier one. The
    fvar metadata and the renamed const growth branch retain the layouts
    proved for the pin reader. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend
  AguaLArenaWordPushPrefix AguaLArenaPackedPushPrefix
  AguaLArenaLiteralPushPrefix AguaLArenaTriplePushPrefix
  AguaLArenaLevelColumnRead AguaLArenaColumnWordPushPrefix AguaLArenaUniverseListReadLoop
  AguaLArenaUniverseListPushPrefix AguaLArenaConstColumnRead AguaLArenaColumnPackedPushPrefix
  AguaLArenaPackedColumnRenaming AguaLArenaColumnPackedPushCode
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLMapExec AguaLMapSource AguaLArenaWriteRecord AguaLCapacityWords AguaLBceArithmetic
  AguaLPendingPinPushes AguaLPendingPinRecord AguaLPendingPinWrites
  AguaLPendingPinColumns AguaLPendingPinFvar AguaLPendingWorkerScratchRecord
  AguaCheckerSourceProgram AguaCheckerSourceData.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend
  AguaLArenaWordPushPrefix AguaLArenaPackedPushPrefix
  AguaLArenaLiteralPushPrefix AguaLArenaTriplePushPrefix
  AguaLArenaLevelColumnRead AguaLArenaColumnWordPushPrefix AguaLArenaUniverseListReadLoop
  AguaLArenaUniverseListPushPrefix AguaLArenaConstColumnRead AguaLArenaColumnPackedPushPrefix
  AguaLArenaPackedColumnRenaming AguaLArenaColumnPackedPushCode
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLMapExec AguaLMapSource AguaLArenaWriteRecord AguaLCapacityWords AguaLBceArithmetic
  AguaLPendingPinPushes AguaLPendingPinRecord AguaLPendingPinWrites
  AguaLPendingPinColumns AguaLPendingPinFvar AguaLPendingWorkerScratchRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerScratchWrites.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec.
Lemma lit_push : AguaLPendingWorkerScratchRecord.Writes CLit.
Proof.
  intros k tail m r t Run.
  destruct (literal_push_prefix (W 0) P (exec P k) (post CLit)
    (State m (localsInit (W 1 :: tail))) r t Run)
    as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CLit k (post CLit) mid r t m
    (written CLit tail) _ _ Mem Room (length CLit tail (or_introl eq_refl))
    (safe CLit (or_introl eq_refl)) Tail).
Qed.

Lemma app_push : AguaLPendingWorkerScratchRecord.Writes CApp.
Proof.
  intros k tail m r t Run.
  destruct (packed_push_prefix P (exec P k) (constructorSchema CApp)
    (W 1073741824) (post CApp)
    (State m (localsInit (W 1 :: tail))) r t (constructor_schema_wf CApp) eq_refl eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CApp k (post CApp) mid r t m
    (written CApp tail) _ _ Mem Room (length CApp tail (or_introl eq_refl))
    (safe CApp (or_introl eq_refl)) Tail).
Qed.

Lemma letE_push : AguaLPendingWorkerScratchRecord.Writes CLet.
Proof.
  intros k tail m r t Run.
  destruct (triple_push_prefix TLet P (exec P k) (post CLet)
    (State m (localsInit (W 1 :: tail))) r t Run)
    as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CLet k (post CLet) mid r t m
    (written CLet tail) _ _ Mem Room (length CLet tail (or_introl eq_refl))
    (safe CLet (or_introl eq_refl)) Tail).
Qed.

Lemma bvar_push : AguaLPendingWorkerScratchRecord.Writes CBVar.
Proof.
  intros k tail m r t Run.
  destruct (word_push_prefix P (exec P k) (constructorSchema CBVar) (post CBVar)
    (State m (localsInit (W 1 :: tail))) r t (constructor_schema_wf CBVar) eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CBVar k (post CBVar) mid r t m
    (written CBVar tail) _ _ Mem Room (length CBVar tail (or_introl eq_refl))
    (safe CBVar (or_introl eq_refl)) Tail).
Qed.

Lemma lam_push : AguaLPendingWorkerScratchRecord.Writes CLam.
Proof.
  intros k tail m r t Run.
  destruct (packed_push_prefix P (exec P k) (constructorSchema CLam)
    (W 67108864) (post CLam)
    (State m (localsInit (W 1 :: tail))) r t (constructor_schema_wf CLam) eq_refl eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CLam k (post CLam) mid r t m
    (written CLam tail) _ _ Mem Room (length CLam tail (or_introl eq_refl))
    (safe CLam (or_introl eq_refl)) Tail).
Qed.

Lemma forall_push : AguaLPendingWorkerScratchRecord.Writes CForall.
Proof.
  intros k tail m r t Run.
  destruct (packed_push_prefix P (exec P k) (constructorSchema CForall)
    (W 67108864) (post CForall)
    (State m (localsInit (W 1 :: tail))) r t (constructor_schema_wf CForall) eq_refl eq_refl Run)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CForall k (post CForall) mid r t m
    (written CForall tail) _ _ Mem Room (length CForall tail (or_introl eq_refl))
    (safe CForall (or_introl eq_refl)) Tail).
Qed.

Lemma proj_push : AguaLPendingWorkerScratchRecord.Writes CProj.
Proof.
  intros k tail m r t Run.
  destruct (triple_push_prefix TProj P (exec P k) (post CProj)
    (State m (localsInit (W 1 :: tail))) r t Run)
    as (mid & Mem & _ & _ & Room & Tail).
  exact (AguaLPendingWorkerScratchRecord.append CProj k (post CProj) mid r t m
    (written CProj tail) _ _ Mem Room (length CProj tail (or_introl eq_refl))
    (safe CProj (or_introl eq_refl)) Tail).
Qed.

Lemma sort_push : AguaLPendingWorkerScratchRecord.Writes CSort.
Proof.
  intros k tail m r t Run.
  destruct (level_column_then P (exec P k) AguaCheckerSourceData0000
    (skipHeads 1 (body (code CSort))) (State m (localsInit (W 1 :: tail))) r t Run)
    as (pre & Heap & _ & Locals & Next).
  destruct (column_word_push_prefix P (exec P k) (constructorSchema CSort)
    59 (post CSort) pre r t (constructor_schema_wf CSort) eq_refl Next)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)) in Mem.
  exact (AguaLPendingWorkerScratchRecord.append CSort k (post CSort) mid r t m
    (written CSort tail) _ _ Mem Room (length CSort tail (or_introl eq_refl))
    (safe CSort (or_introl eq_refl)) Tail).
Qed.

Lemma ls_push : AguaLPendingWorkerScratchRecord.Writes CLevels.
Proof.
  intros k tail m r t Run.
  destruct (universe_list_read_then P AguaCheckerSourceData0000 k
    (skipHeads 1 (body (code CLevels))) (State m (localsInit (W 1 :: tail))) r t Run)
    as (pre & Heap & _ & Locals & Next).
  destruct (universe_list_push_prefix P (exec P k) (post CLevels) pre r t Next)
    as (mid & Mem & _ & _ & _ & Room & Tail).
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),(Locals 3%nat ltac:(lia)) in Mem.
  exact (AguaLPendingWorkerScratchRecord.append CLevels k (post CLevels) mid r t m
    (written CLevels tail) _ _ Mem Room (length CLevels tail (or_intror eq_refl))
    (safe CLevels (or_intror eq_refl)) Tail).
Qed.

Lemma const_push : AguaLPendingWorkerScratchRecord.Writes CConst.
Proof.
  intros k tail m r t Run.
  destruct (const_column_then P k AguaCheckerSourceData0000
    (skipHeads 1 (body (code CConst))) (State m (localsInit (W 1 :: tail))) r t Run)
    as (pre & Heap & _ & Locals & Next).
  rewrite mapped in Next.
  destruct (map_exec_success P (Datatypes.S k) constGrowthLocal originalConst pre r t
    const_growth_local_injective ltac:(rewrite exec_unroll; exact Next))
    as (last & Execution & Final & _).
  rewrite exec_unroll in Execution. rewrite Final.
  destruct (column_packed_push_prefix P (exec P k) (constructorSchema CConst)
    (W 67108864) 60 (skipHeads 9 originalConst) (pullLocals constGrowthLocal pre) r last
    (constructor_schema_wf CConst) eq_refl eq_refl Execution)
    as (mid & Mem & _ & _ & _ & _ & _ & _ & Room & Tail).
  cbn [pullLocals heap locals constGrowthLocal Nat.eqb Nat.leb andb] in Mem,Room.
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)) in Mem.
  exact (AguaLPendingWorkerScratchRecord.append CConst k (skipHeads 9 originalConst) mid r last m
    (written CConst tail) _ _ Mem Room (length CConst tail (or_introl eq_refl))
    const_safe Tail).
Qed.

Local Opaque U W len64.
Local Ltac reduce H :=
  cbn [step evalE evalC evalCmp bind setHeap setLoc locals heap Nat.eqb] in H.
Local Ltac store_word H :=
  match type of H with
  | context [if bound ?idx ?xs then _ else _] =>
    destruct (bound idx xs); reduce H; [|discriminate]
  end.

Lemma write k rest s r t :
  locals s 0 = W 1 -> suffix CFVar rest = true ->
  step P (exec P k) (writeFvar rest) s = Ok (r,t) ->
  AguaLPendingWorkerScratchRecord.Added CFVar (heap s) (heap t) [locals s 1;locals s 2].
Proof.
  intros Tier Safe Run. unfold writeFvar in Run. reduce Run.
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [c|] eqn:Count;
    reduce Run; [|discriminate]
  end.
  destruct (U (W 67108864) <=? U c) eqn:Cap; reduce Run; [discriminate|].
  destruct (U (evalBin BShr (len64 (heap s) (tierA 25 (locals s 0))) (W 1)) <=? U c)
    eqn:Space; reduce Run; [discriminate|].
  destruct (U (len64 (heap s) (tierA 61 (locals s 0))) <=? U c);
    reduce Run; [discriminate|].
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [slots|] eqn:Header;
    reduce Run; [|discriminate]
  end.
  store_word Run. store_word Run.
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [offset|] eqn:Offset;
    reduce Run; [|discriminate]
  end.
  match type of Run with
  | context [ld64 ?m ?a ?i] =>
    unfold ld64 at 1 in Run; unfold AguaL.checked at 1 in Run;
    destruct (getZ (words m a) (U i)) as [generation|] eqn:Generation;
    reduce Run; [|discriminate]
  end.
  store_word Run. store_word Run. store_word Run.
  assert (C : count (constructorSchema CFVar) (heap s) (locals s 0) = c).
  { unfold count,readWord,getD. cbn [constructorSchema countAddress].
    cbn [evalBin] in Count. rewrite Count. reflexivity. }
  assert (Room : PushRoom (constructorSchema CFVar) (heap s) (locals s 0)).
  { apply room. rewrite C. apply Z.leb_gt in Cap. exact Cap.
    rewrite C. apply Z.leb_gt in Space. exact Space. }
  rewrite Tier in Room.
  match type of Run with
  | step _ _ _ ?mid = _ =>
    refine (AguaLPendingWorkerScratchRecord.append CFVar k rest mid r t (heap s)
      [locals s 1;locals s 2] (locals s 3) (packKey (locals s 1) (locals s 2))
      _ Room eq_refl Safe Run)
  end.
  rewrite <- Tier,C.
  rewrite !words_set64_other in Offset by (intro Same; apply (f_equal arr) in Same; discriminate).
  rewrite !words_set64_other in Generation by (intro Same; apply (f_equal arr) in Same; discriminate).
  unfold appendRecord. cbn [writeRecord]. unfold address.
  cbn [constructorSchema recordWidth recordArray slotArray countAddress].
  rewrite add_zero. unfold slotAddress,slotStart,slotOffset,slotBase,readWord,getD.
  rewrite Offset,Generation. rewrite Tier. reflexivity.
Qed.

Theorem fvar_push : AguaLPendingWorkerScratchRecord.Writes CFVar.
Proof.
  intros k tail m r t Run. unfold AguaLPendingWorkerScratchRecord.Start in Run. rewrite layout in Run.
  cbn [step] in Run.
  destruct (bind_ok Run) as [[fl pre] [First Rest]].
  destruct (metadata_frame _ _ _ _ _ _ checked First) as [Signal [Heap Locals]].
  subst fl.
  pose proof (write k (post CFVar) pre r t
    (Locals 0%nat ltac:(lia)) (safe CFVar (or_introl eq_refl)) Rest) as Add.
  rewrite Heap,(Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)) in Add.
  exact Add.
Qed.

Theorem writes c : Covered c -> AguaLPendingWorkerScratchRecord.Writes c.
Proof.
  intro Yes. destruct c; try (destruct Yes as [H|H]; discriminate).
  - exact lit_push.
  - exact app_push.
  - exact sort_push.
  - exact const_push.
  - exact letE_push.
  - exact bvar_push.
  - exact fvar_push.
  - exact lam_push.
  - exact forall_push.
  - exact proj_push.
  - exact ls_push.
Qed.
End AguaLPendingWorkerScratchWrites.
