(** Rows visible after intern_sort are old rows or carry its input key.
    The real persistent and scratch pushes supply the field equalities. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLReadOnlyCalls AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLFrontIdGet
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingPinFootprint
  AguaLPendingWorkerPushRows AguaLPendingWorkerInternerViews
  AguaLPendingExprRows AguaCheckerSourcePart025 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLBcePostContract AguaLBcePost AguaLReadOnlyCalls AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLFrontIdGet
  AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingExprKeys.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingPinFootprint.
Module R := AguaLPendingWorkerPushRows.
Module V := AguaLPendingWorkerInternerViews.

Lemma sort_code : lookup P "intern_sort" = Some AguaCheckerSourceFn0831.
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
Lemma framed m t u i x : StoreReadFrame (constructorSchema CSort) m t ->
  Row t u i x -> Row m u i x.
Proof.
  intros Keep (Small & Open & Count & Read). split;[exact Small|].
  rewrite (read_frame_open _ _ _ Keep) in Open. split;[exact Open|].
  change (U i < U (count (constructorSchema CSort) t u)) in Count.
  rewrite (read_frame_count _ _ _ Keep u Small) in Count.
  split;[exact Count|]. unfold ld64 in Read.
  pose proof (proj1 (read_frame_arrays _ _ _ Keep u)) as Same.
  change (words t (tierA 16 u) = words m (tierA 16 u)) in Same.
  rewrite Same in Read. exact Read.
Qed.

Lemma scalar m u i :
  AguaLArenaSchema.field (constructorSchema CSort) m u i (W 0) = readWord m (tierA 16 u) i.
Proof.
  change (readWord m (tierA 16 u) (add (mul i (W 1)) (W 0)) = readWord m (tierA 16 u) i).
  rewrite add_zero. unfold mul. change (U (W 1)) with 1. now rewrite Z.mul_1_r,W_U.
Qed.
Lemma load m t a i x :
  List.length (words t a) = List.length (words m a) ->
  readWord t a i = readWord m a i ->
  ld64 t a i = Ok x -> ld64 m a i = Ok x.
Proof.
  intros Size Keep Read.
  pose proof (@ld64_bound _ _ _ _ Read) as Bound. rewrite Size in Bound.
  rewrite <- (front_id_ld64 _ _ _ _ Read),Keep.
  unfold ld64,readWord,getD. rewrite getZ_word.
  destruct (nth_error (words m a) (Z.to_nat (U i))) eqn:E;[reflexivity|].
  apply nth_error_None in E. pose proof (U_range i). lia.
Qed.
Lemma pushed k u key tail s replies t :
  U u < 2 ->
  invoke P (exec P k) "sort_push" (u::key::tail) s = Ok (replies,t) ->
  Origin key (heap s) (heap t).
Proof.
  intros Tier Run v i x (Small & Open & Count & Read).
  pose proof (AguaLPendingPinPushes.frame CSort k _ _ _ _ Run) as Frame.
  destruct (R.push CSort k u (key::tail) s replies t (or_introl eq_refl) Tier Run v Small)
    as [[_ Old] Fresh].
  change (U i < R.n CSort (heap t) v) in Count.
  destruct (Z_lt_ge_dec (U i) (R.n CSort (heap s) v)) as [Inside|Added].
  - left. split;[exact Small|]. rewrite (F.flag _ _ _ Frame) in Open.
    split;[exact Open|]. split;[exact Inside|].
    specialize (Old i Inside (W 0) eq_refl). rewrite !scalar in Old.
    exact (load _ _ _ _ _ (proj2 (proj2 (@invoke_sizes P (exec P k) _ _ _ _ _
      (@fsound_exec P k) Run)) _) Old Read).
  - right. specialize (Fresh i ltac:(lia)). rewrite scalar in Fresh.
    rewrite (front_id_ld64 _ _ _ _ Read) in Fresh. exact Fresh.
Qed.

(** The input key stays in local zero through all prior find calls,
    both conditionals, and the computed hash assignment. *)
Definition nonzero xs := forallb (fun j => negb (Nat.eqb j 0)) xs.
Definition payload args := match args with
  | Const u :: Var j :: _ => (U u <? 2) && Nat.eqb j 0
  | _ => false
  end.
Fixpoint clean c := match c with
  | Skip | Return _ | Stop _ => true
  | Assign j _ => negb (Nat.eqb j 0)
  | Seq a b | Ite _ a b => clean a && clean b
  | Call xs f args => nonzero xs &&
       (V.reader f || (String.eqb f "sort_push" && payload args))
  | _ => false
  end.
Lemma literal : clean (body AguaCheckerSourceFn0831) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma key_arg args s values :
  payload args = true -> evalArgs args s = Ok values ->
  exists u tail, values = u :: locals s 0 :: tail /\ U u < 2.
Proof.
  destruct args as [|a rest];[discriminate|]. destruct a;try discriminate.
  destruct rest as [|b rest];[discriminate|]. destruct b;try discriminate.
  cbn [payload evalArgs evalE bind]. intros Pair Run.
  apply andb_true_iff in Pair as [Tier Eq]. apply Nat.eqb_eq in Eq. subst.
  destruct (evalArgs rest s) as [tail|err];[|discriminate].
  injection Run as Same. subst values. eexists. exists tail.
  split;[reflexivity|now apply Z.ltb_lt].
Qed.
Lemma untouched xs : nonzero xs = true -> ~In 0%nat xs.
Proof.
  intros Check Member. apply forallb_forall with (x:=0%nat) in Check;
    [discriminate|exact Member].
Qed.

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
    + rewrite setLocs_out by (apply untouched;exact Away).
      rewrite (@invoke_locals _ _ _ _ _ _ _ Call). reflexivity.
    + rewrite setLocs_heap. apply orb_true_iff in Kind as [Read|Push].
      * rewrite (read_only_call V.reader P k f values s replies mid
          (read_only_program_closed _ _ V.readonly) Read Call). apply same.
      * apply andb_true_iff in Push as [Name Shape]. apply String.eqb_eq in Name. subst f.
        destruct (key_arg _ _ _ Shape Args) as (u & tail & Eq & Tier). subst values.
        exact (pushed _ _ _ _ _ _ _ Tier Call).
  - destruct (bind_ok Run) as [v [_ Err]]. discriminate Err.
Qed.
Theorem intern k key s vs t :
  invoke P (exec P k) "intern_sort" [key] s = Ok (vs,t) ->
  Origin key (heap s) (heap t).
Proof.
  intro Run. destruct (@invoke_body _ _ _ _ _ _ _ _ sort_code Run)
    as (r & last & Body & _ & End). subst t.
  destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. exact (proj2 (step_key k _ literal _ _ _ Body)).
Qed.
End AguaLPendingExprKeys.
Print Assumptions AguaLPendingExprKeys.intern.
