(** Successor rows visible after a real intern_succ came either
    from the input heap or the supplied child. Both tier-specific
    push prefixes are checked without requiring a graph invariant.
    Adapted from AguaLPendingParamRows. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLReadOnlyCalls AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLFrontIdGet
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingPinFootprint
  AguaLPendingWorkerPushRows AguaLPendingWorkerInternerViews
  AguaLPendingExprKeys AguaLArenaLevelColumnRead AguaLArenaColumnWordPushPrefix AguaLArenaSchemaArrays
  AguaLPendingPinRecord AguaLPendingWorkerScratchRecord
  AguaCheckerSourceData AguaCheckerSourcePart026 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLReadOnlyCalls AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLFrontIdGet
  AguaLArenaLevelColumnRead AguaLArenaColumnWordPushPrefix AguaLArenaSchemaArrays.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRows.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingPinFootprint.
Module R := AguaLPendingWorkerPushRows.
Module E := AguaLPendingExprKeys.
Module Pn := AguaLPendingPinRecord.
Module S := AguaLPendingWorkerScratchRecord.
Module Wt := AguaLPendingPinWrites.
Definition reader := String.eqb "succ_find".
Lemma readonly : ReadOnlyClosed reader P.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.

Definition Row (m:mem) (u i x:word) :=
  U u < 2 /\ (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0) /\
  U i < U (readWord m (tier0 1) (add (W 6) u)) /\
  ld64 m (tierA 6 u) i = Ok x.


Lemma succ_code : lookup P "intern_succ" = Some AguaCheckerSourceFn0832.
Proof. reflexivity. Qed.

Definition Origin key m t := forall u i x, Row t u i x -> Row m u i x \/ x = key.
Lemma same key m : Origin key m m.
Proof. intros u i x R0. now left. Qed.
Lemma trans key m t w : Origin key m t -> Origin key t w -> Origin key m w.
Proof.
  intros A B u i x Read. destruct (B _ _ _ Read) as [Old|Key].
  - exact (A _ _ _ Old).
  - now right.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Lemma framed m t u i x : StoreReadFrame (constructorSchema CSucc) m t ->
  Row t u i x -> Row m u i x.
Proof.
  intros Keep (Small & Open & Count & Read). split;[exact Small|].
  rewrite (read_frame_open _ _ _ Keep) in Open. split;[exact Open|].
  change (U i < U (count (constructorSchema CSucc) t u)) in Count.
  rewrite (read_frame_count _ _ _ Keep u Small) in Count.
  split;[exact Count|]. unfold ld64 in Read.
  pose proof (proj1 (read_frame_arrays _ _ _ Keep u)) as Same.
  change (words t (tierA 6 u) = words m (tierA 6 u)) in Same.
  rewrite Same in Read. exact Read.
Qed.

Lemma scalar m u i :
  AguaLArenaSchema.field (constructorSchema CSucc) m u i (W 0) = readWord m (tierA 6 u) i.
Proof.
  change (readWord m (tierA 6 u) (add (mul i (W 1)) (W 0)) = readWord m (tierA 6 u) i).
  rewrite add_zero. unfold mul. change (U (W 1)) with 1. now rewrite Z.mul_1_r,W_U.
Qed.
Lemma suffix : Pn.suffix CSucc (Wt.skipHeads 10 (body (AguaLPendingPinPushes.code CSucc))) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma push k u key tail s replies t :
  U u < 2 -> invoke P (exec P k) "succ_push" (u::key::tail) s = Ok (replies,t) ->
  R.Changed CSucc (heap s) (heap t) [key].
Proof.
  intros Tier Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ (AguaLPendingPinPushes.source CSucc) Run)
    as (flag & last & Body & _ & Final). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|]. rewrite exec_unroll in Body.
  destruct (level_column_then P (exec P k) AguaCheckerSourceData0000
    (Wt.skipHeads 1 (body (AguaLPendingPinPushes.code CSucc)))
    (State (heap s) (localsInit (u::key::tail))) flag last Body)
    as (pre & Heap & _ & Locals & Next).
  destruct (column_word_push_prefix P (exec P k) (constructorSchema CSucc)
    55 (Wt.skipHeads 10 (body (AguaLPendingPinPushes.code CSucc))) pre flag last
    (constructor_schema_wf CSucc) eq_refl Next)
    as (mid & Mem & _ & _ & _ & _ & _ & Room & Tail).
  rewrite Heap,(Locals 0%nat ltac:(lia)) in Mem,Room.
  rewrite (Locals 1%nat ltac:(lia)) in Mem.
  change (locals (State (heap s) (localsInit (u::key::tail))) 0) with u in Mem,Room.
  destruct (tier_small_cases _ Tier) as [Eq|Eq];subst u.
  - exact (R.low _ _ _ _ (Pn.append CSucc k (Wt.skipHeads 10 (body (AguaLPendingPinPushes.code CSucc))) mid flag last (heap s)
      [key] _ _ Mem Room eq_refl suffix Tail)).
  - exact (R.high _ _ _ _ (S.append CSucc k (Wt.skipHeads 10 (body (AguaLPendingPinPushes.code CSucc))) mid flag last (heap s)
      [key] _ _ Mem Room eq_refl suffix Tail)).
Qed.

Lemma pushed k u key tail s replies t :
  U u < 2 ->
  invoke P (exec P k) "succ_push" (u::key::tail) s = Ok (replies,t) ->
  Origin key (heap s) (heap t).
Proof.
  intros Tier Run v i x (Small & Open & Count & Read).
  pose proof (AguaLPendingPinPushes.frame CSucc k _ _ _ _ Run) as Frame.
  destruct (push k u key tail s replies t Tier Run v Small)
    as [[_ Old] Fresh].
  change (U i < R.n CSucc (heap t) v) in Count.
  destruct (Z_lt_ge_dec (U i) (R.n CSucc (heap s) v)) as [Inside|Added].
  - left. split;[exact Small|]. rewrite (F.flag _ _ _ Frame) in Open.
    split;[exact Open|]. split;[exact Inside|].
    specialize (Old i Inside (W 0) eq_refl). rewrite !scalar in Old.
    exact (E.load _ _ _ _ _ (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _
      (@fsound_exec P k) Run)) _) Old Read).
  - right. specialize (Fresh i ltac:(lia)). rewrite scalar in Fresh.
    rewrite (front_id_ld64 _ _ _ _ Read) in Fresh. exact Fresh.
Qed.

(** The input key stays in local zero through all prior find calls,
    both conditionals, and the computed hash assignment. *)
Fixpoint clean c := match c with
  | Skip | Return _ | Stop _ => true
  | Assign j _ => negb (Nat.eqb j 0)
  | Seq a b | Ite _ a b => clean a && clean b
  | Call xs f args => E.nonzero xs &&
       (reader f || (String.eqb f "succ_push" && E.payload args))
  | _ => false
  end.
Lemma literal : clean (body AguaCheckerSourceFn0832) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma step_key k cmd :
  clean cmd = true -> forall s r t,
  step P (exec P k) cmd s = Ok (r,t) ->
  locals t 0 = locals s 0 /\ Origin (locals s 0) (heap s) (heap t).
Proof.
  induction cmd as
    [|x e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IH| |es|xs f args
    |e|g e|a u i e|dest di source si n|dest di source si n|x source i e classes|a u i e];
    intros Safe s r t Run; cbn [clean] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal End. subst t. exact (conj eq_refl (same _ _)).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal End. subst t.
    split;[|apply same]. apply negb_true_iff in Safe.
    change ((if Nat.eqb 0 x then v else locals s 0) = locals s 0).
    rewrite Nat.eqb_sym,Safe. reflexivity.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[signal mid] [First Rest]].
    destruct (IHa A s signal mid First) as [Loc Before]. destruct signal.
    + destruct (IHb B mid r t Rest) as [End After]. rewrite Loc in End,After.
      exact (conj End (trans _ _ _ _ Before After)).
    + injection Rest as Signal End. subst t. exact (conj Loc Before).
    + injection Rest as Signal End. subst t. exact (conj Loc Before).
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [v [_ Branch]].
    destruct v;[exact (IHa A _ _ _ Branch)|exact (IHb B _ _ _ Branch)].
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal End.
    subst t. exact (conj eq_refl (same _ _)).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal End. subst t.
    apply andb_true_iff in Safe as [Away Kind].
    split.
    + rewrite setLocs_out by (apply E.untouched;exact Away).
      rewrite (@invoke_locals _ _ _ _ _ _ _ Call). reflexivity.
    + rewrite setLocs_heap. apply orb_true_iff in Kind as [Read|Push].
      * rewrite (read_only_call reader P k f values s replies mid
          readonly Read Call). apply same.
      * apply andb_true_iff in Push as [Name Shape]. apply String.eqb_eq in Name. subst f.
        destruct (E.key_arg _ _ _ Shape Args) as (u & tail & Eq & Tier). subst values.
        exact (pushed _ _ _ _ _ _ _ Tier Call).
  - destruct (bind_ok Run) as [v [_ Err]]. discriminate Err.
Qed.
Theorem intern k key s vs t :
  invoke P (exec P k) "intern_succ" [key] s = Ok (vs,t) ->
  Origin key (heap s) (heap t).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ succ_code Run)
    as (r & last & Body & _ & End). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. exact (proj2 (step_key k _ literal _ _ _ Body)).
Qed.
End AguaLPendingTempRows.
Print Assumptions AguaLPendingTempRows.intern.

