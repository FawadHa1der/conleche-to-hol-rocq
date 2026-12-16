(** At an ordinary worker prefix, readable levels in sort rows survive
    primitive writes, pool operations and the constructor interners.
    Only a newly visible sort row requires a fact about an input key. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame AguaLPendingPinFootprint
  AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingExprKeys AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingExprRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingExprFlow.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module M := AguaLPendingMissEffects.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.

Definition Keys root fuel args initial :=
  forall owner k outputs es s key replies t,
    Reach root fuel args initial owner (Datatypes.S k) (Call outputs "intern_sort" es) s ->
    evalArgs es s = Ok [key] ->
    invoke P (exec P k) "intern_sort" [key] s = Ok (replies,t) ->
    (exists u i, Row (heap t) u i key /\ ~ Row (heap s) u i key) ->
    AguaLPendingWorkerGraphEffects.Readable (heap s) key.

Lemma word_cases (x y:word) : x = y \/ x <> y.
Proof.
  destruct (X64Words.eqb x y) eqn:E.
  - left. now apply X64Words.eqb_spec.
  - right. now apply X64Words.eqb_false.
Qed.

Lemma row_cases m u i x : Row m u i x \/ ~ Row m u i x.
Proof.
  unfold Row.
  destruct (Z_lt_ge_dec (U u) 2) as [Small|Large];
    [|right;intros [Impossible _];lia].
  assert (Open : (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0) \/
                  ~ (u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0)).
  { destruct (word_cases u (W 0)) as [Zero|Nonzero];[left;now left|].
    destruct (word_cases (readWord m (tier0 1) (W 1)) (W 0)) as [Off|On].
    - right. intros [Eq|Ne];[exact (Nonzero Eq)|exact (Ne Off)].
    - left. now right. }
  destruct Open as [Enabled|Disabled];
    [|right;intros [_ [Impossible _]];exact (Disabled Impossible)].
  destruct (Z_lt_ge_dec (U i) (U (readWord m (tier0 1) (add (W 16) u)))) as [InRange|Past];
    [|right;intros [_ [_ [Impossible _]]];lia].
  destruct (ld64 m (tierA 16 u) i) as [v|err];
    [|right;intros [_ [_ [_ Impossible]]];discriminate].
  destruct (word_cases v x) as [Same|Other].
  - subst v. exact (or_introl (conj Small (conj Enabled (conj InRange eq_refl)))).
  - right. intros [_ [_ [_ Impossible]]]. apply Other. now injection Impossible.
Qed.

Lemma framed m t y :
  StoreReadFrame (constructorSchema CSort) m t ->
  Observed y m -> Advance y t -> Sorts m -> Sorts t.
Proof.
  intros Frame Seen (z & End & More) Before u i x At.
  exact (M.grow _ _ _ _ _ Seen End More
    (Before _ _ _ (AguaLPendingExprKeys.framed _ _ _ _ _ Frame At))).
Qed.

Lemma leaf_sorts root fuel args initial owner k outputs f es s values replies t y :
  Keys root fuel args initial -> leaf f = true ->
  Reach root fuel args initial owner (Datatypes.S k) (Call outputs f es) s ->
  evalArgs es s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  Observed y (heap s) -> Advance y (heap t) ->
  Sorts (heap s) -> Sorts (heap t).
Proof.
  intros Added Select Path Args Run Seen After Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    destruct (F.cases c CSort) as [Same|Different].
    + subst c. pose proof (I.size CSort _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
      destruct values as [|key [|next tail]];try discriminate Size.
      destruct After as (z & End & More). intros u i x At.
      apply (M.grow _ _ _ _ _ Seen End More).
      destruct (row_cases (heap s) u i x) as [Old|Fresh].
      * exact (Before _ _ _ Old).
      * destruct (AguaLPendingExprKeys.intern _ _ _ _ _ Run _ _ _ At) as [Old|Eq].
        -- exact (False_rect _ (Fresh Old)).
        -- subst x. apply (Added _ _ _ _ _ _ _ _ Path Args Run).
           exists u,i. exact (conj At Fresh).
    + exact (framed _ _ y (F.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Run) Different)
        Seen After Before).
  - exact (framed _ _ y (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run)
      CSort eq_refl) Seen After Before).
Qed.

Definition Live m := (exists y, Observed y m) /\ Sorts m.

Lemma restore m t : Reads m t -> Live m -> Live t.
Proof.
  intros Frame [[y Seen] Before].
  pose proof (AguaLPendingGraphState.read _ _ _ Frame Seen) as New.
  split;[exists y;exact New|].
  exact (framed _ _ _ (proj1 Frame CSort) Seen (stay _ _ New) Before).
Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Support : Leaves root fuel actual initial.
Hypothesis Added : Keys root fuel actual initial.

Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Select Path Args Call [[y Seen] Before].
  pose proof (Support _ _ _ _ _ _ _ _ _ Select Path Args Call y Seen) as After.
  split.
  - destruct After as (z & End & _). exists z. exact End.
  - exact (leaf_sorts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Added Select Path Args Call
      Seen After Before).
Qed.

Definition Sound n := forall c owner s r t,
  safe c = true -> site owner n c s ->
  exec P n c s = Ok (r,t) ->
  Live (heap s) -> Live (heap t).

Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Safe Path Run Seen;
    rewrite exec_unroll in Run; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact Seen.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact Seen.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (restore _ _ (plain _ _ _ _ _ v Safe Index) Seen).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Live (heap mid)).
    { refine (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) _ Seen).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + refine (IHd owner mid r t B
        (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) _ After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + refine (IHc owner s r t A Chosen _ Seen). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t B Chosen _ Seen). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Live (heap mid)).
      { refine (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) _ Seen).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) Rest After).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact Seen.
  - injection Run as Signal Last. subst t. exact Seen.
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. exact Seen.
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ (proj1 (closed _ checked _ _ Lookup) Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Body Seen).
    + exact (live_leaf _ _ _ _ _ _ _ _ _ Stop Path Args Call Seen).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (restore _ _ (tier _ a u i e value j v Safe) Seen).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ Run. discriminate Run.
Qed.

Theorem final replies t :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,t) ->
  Live initial -> Live t.
Proof.
  intros Allowed Run Seen.
  destruct (AguaLPendingWorkerGraphFlow.start _ _ _ _ _ _ Allowed Run)
    as (fd & r & last & Lookup & Safe & Body & Back).
  rewrite <- Back.
  exact (sound _ _ _ _ _ _ Safe (@Begin _ _ _ _ _ Lookup) Body Seen).
Qed.

Lemma prefix owner k c s mid :
  safe c = true -> site owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (Normal,mid) ->
  Live (heap s) -> Live (heap mid).
Proof.
  intros Safe Path Run Seen.
  refine (sound (Datatypes.S k) c owner s Normal mid Safe Path _ Seen).
  rewrite exec_unroll. exact Run.
Qed.

Theorem path owner n c s :
  ordinary root = true -> Live initial -> site owner n c s ->
  silent c = true \/ (safe c = true /\ Live (heap s)).
Proof.
  intros Root Start Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - right. exact (conj (proj1 (closed _ checked _ _ Lookup) Root) Start).
  - destruct IH as [Quiet|[Safe Seen]].
    + left. exact (proj1 (proj1 (andb_true_iff _ _) Quiet)).
    + apply andb_true_iff in Safe as [A B]. right. exact (conj A Seen).
  - destruct IH as [Quiet|[Safe Seen]].
    + left. exact (proj2 (proj1 (andb_true_iff _ _) Quiet)).
    + apply andb_true_iff in Safe as [A B]. right. split; [exact B|].
      exact (prefix _ _ _ _ _ A (@First _ _ _ _ _ _ _ _ _ Path) Prefix Seen).
  - destruct IH as [Quiet|[Safe Seen]].
    + left. apply andb_true_iff in Quiet as [A B]. destruct value;assumption.
    + right. apply andb_true_iff in Safe as [A B].
      destruct value;[exact (conj A Seen)|exact (conj B Seen)].
  - exact IH.
  - destruct IH as [Quiet|[Safe Seen]].
    + left. exact Quiet.
    + right. split; [exact Safe|].
      exact (prefix owner k a s mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        Body Seen).
  - destruct IH as [Quiet|[Safe Seen]].
    + left. exact (proj2 (closed _ checked _ _ Lookup) Quiet).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. exact (conj (proj1 (closed _ checked _ _ Lookup) Go) Seen).
      * left. exact (proj2 (closed _ checked _ _ Lookup) (leaf_hidden _ Leaf)).
Qed.
End Route.
End AguaLPendingExprFlow.
Print Assumptions AguaLPendingExprFlow.path AguaLPendingExprFlow.final.
