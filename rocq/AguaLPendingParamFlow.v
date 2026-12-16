(** Names in visible parameter rows are read against the worker's
    entry heap. The name-frame theorem transports readability in
    both directions. The interner can only add its supplied name.
    Adapted from AguaLPendingExprFlow. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerGraphFlow AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingPersistentCode AguaLPendingNameFrame
  AguaLPendingKeyScope AguaLPendingKeyValues AguaLPendingParamRows
  AguaLPendingParamOrigins AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamFlow.
Local Notation P := AguaCheckerSourceProgram.
Module I := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Module K := AguaLPendingKeyScope.
Module N := AguaLPendingNameFrame.
Module R := AguaLPendingParamRows.
Module V := AguaLPendingKeyValues.
Module O := AguaLPendingParamOrigins.
Local Opaque AguaCheckerSourceProgram U W set64 ld64.

Definition Rows initial m := forall u i x, R.Row m u i x -> V.Named initial x.
Definition Table m := Rows m m.
Lemma reverse m t : N.Frame m t -> N.Frame t m.
Proof. intros [A C]. split;intros; symmetry; [apply A|apply C];assumption. Qed.
Lemma framed initial m t :
  StoreReadFrame (constructorSchema CParam) m t -> Rows initial m -> Rows initial t.
Proof.
  intros Frame Before u i x At. exact (Before _ _ _ (R.framed _ _ _ _ _ Frame At)).
Qed.
Lemma restore initial m t : Reads m t -> Rows initial m -> Rows initial t.
Proof. intro Frame. exact (framed _ _ _ (proj1 Frame CParam)). Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Local Notation Live := (Rows initial).
Hypothesis Active : AguaLPendingPersistentCode.active root = true.
Hypothesis Sources : O.Sources root fuel actual initial.

Lemma live_leaf owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values -> invoke P (exec P k) f values s = Ok (replies,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Select Path Args Run Before.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (I.cover _ Main) as (c & Good & Equal). subst f.
    destruct (F.cases c CParam) as [Same|Different].
    + subst c. pose proof (I.size CParam _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
      destruct values as [|key [|next tail]];try discriminate Size.
      intros u i x At. destruct (R.intern _ _ _ _ _ Run _ _ _ At) as [Old|Added].
      * exact (Before _ _ _ Old).
      * subst x. destruct (Sources _ _ _ _ _ _ Path Args) as [(d & j & Row)|Named].
        -- exact (Before _ _ _ Row).
        -- exact (N.readable _ _ _ (reverse _ _
             (N.preserved _ _ _ _ _ _ _ _ Active Path)) Named).
    + exact (framed _ _ _ (F.other _ _ _ _ (I.frame _ _ _ _ _ _ Good Run) Different)
        Before).
  - exact (framed _ _ _ (proj1 (AguaLPendingWorkerPoolFrame.frame _ _ _ _ _ _ Other Run)
      CParam eq_refl) Before).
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
    exact (restore _ _ _ (plain _ _ _ _ _ v Safe Index) Seen).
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
    exact (restore _ _ _ (tier _ a u i e value j v Safe) Seen).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ Run. discriminate Run.
Qed.

Theorem final replies t :
  ordinary root = true -> run P fuel root actual initial = Ok (replies,t) ->
  Table initial -> Table t.
Proof.
  intros Allowed Run Seen.
  destruct (AguaLPendingWorkerGraphFlow.start _ _ _ _ _ _ Allowed Run)
    as (fd & r & last & Lookup & Safe & Body & Back).
  pose proof (sound _ _ _ _ _ _ Safe (@Begin _ _ _ _ _ Lookup) Body Seen) as After.
  rewrite Back in After.
  intros u i x Row. exact (N.readable _ _ _ (N.call _ _ _ _ _ _ Active Run)
    (After _ _ _ Row)).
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
  ordinary root = true -> Table initial -> site owner n c s ->
  (hidden owner = true /\ silent c = true) \/ (safe c = true /\ Live (heap s)).
Proof.
  intros Root Start Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - right. exact (conj (proj1 (closed _ checked _ _ Lookup) Root) Start).
  - destruct IH as [[Below Quiet]|[Safe Seen]].
    + left. exact (conj Below (proj1 (proj1 (andb_true_iff _ _) Quiet))).
    + apply andb_true_iff in Safe as [A B]. right. exact (conj A Seen).
  - destruct IH as [[Below Quiet]|[Safe Seen]].
    + left. exact (conj Below (proj2 (proj1 (andb_true_iff _ _) Quiet))).
    + apply andb_true_iff in Safe as [A B]. right. split; [exact B|].
      exact (prefix _ _ _ _ _ A (@First _ _ _ _ _ _ _ _ _ Path) Prefix Seen).
  - destruct IH as [[Below Quiet]|[Safe Seen]].
    + left. apply andb_true_iff in Quiet as [A B]. split;[exact Below|destruct value;assumption].
    + right. apply andb_true_iff in Safe as [A B].
      destruct value;[exact (conj A Seen)|exact (conj B Seen)].
  - exact IH.
  - destruct IH as [Quiet|[Safe Seen]].
    + left. exact Quiet.
    + right. split; [exact Safe|].
      exact (prefix owner k a s mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard)
        Body Seen).
  - destruct IH as [[_ Quiet]|[Safe Seen]].
    + left. exact (conj Quiet (proj2 (closed _ checked _ _ Lookup) Quiet)).
    + cbn [safe] in Safe. apply orb_true_iff in Safe as [Go|Leaf].
      * right. exact (conj (proj1 (closed _ checked _ _ Lookup) Go) Seen).
      * left. exact (conj (leaf_hidden _ Leaf)
          (proj2 (closed _ checked _ _ Lookup) (leaf_hidden _ Leaf))).
Qed.

Theorem params : ordinary root = true -> Table initial ->
  K.Params root fuel actual initial "lv_intern".
Proof.
  intros Allowed Start k s outputs es x Path Args.
  destruct (path _ _ _ _ Allowed Start Path) as [[Below _]|[_ Before]];[discriminate Below|].
  destruct (Sources _ _ _ _ _ _ Path Args) as [(u & i & Row)|Named];[|exact Named].
  exact (N.readable _ _ _ (N.preserved _ _ _ _ _ _ _ _ Active Path) (Before _ _ _ Row)).
Qed.
End Route.
End AguaLPendingParamFlow.
Print Assumptions AguaLPendingParamFlow.params AguaLPendingParamFlow.final.
