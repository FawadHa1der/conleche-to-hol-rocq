(** Width of stamped zero-second-key memo payloads along the emitted
    worker trace. The initial cache denotes levels, which are bounded.
    Every subsequent write is bounded by the source guard. Adapted
    from the prefix argument in AguaLPendingMemoSortFlow. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaHandle AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerGraphFlow AguaLPendingMemoSortRows AguaLPendingMemoSortHits
  AguaLPendingMemoSortFrame AguaLPendingTempHandles AguaLPendingTempSortMemo
  AguaLPendingTempMemoArgument AguaLPendingTempMemoTable AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaHandle AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLPendingLqPath AguaLPendingWorkerGraphEffects AguaLPendingMemoSortFrame
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempMemoFlow.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingMemoSortFrame.
Module G := AguaLPendingWorkerGraphCode.
Module R := AguaLPendingMemoSortRows.
Module T := AguaLPendingTempMemoTable.
Module L := AguaLPendingTempSortMemo.
Definition Table := T.Table Low.
Local Opaque AguaCheckerSourceProgram W U exec set64.

Lemma readable m x : Readable m x -> Low x.
Proof.
  intros (nf & [|lf] & u & Read);[discriminate|].
  cbn [denotePhysicalLevel] in Read.
  unfold physicalLevelView in Read.
  destruct (U x <? hmodulus) eqn:E;[exact (proj1 (Z.ltb_lt _ _) E)|discriminate].
Qed.
Lemma initial_table m : R.Table m -> Table m.
Proof.
  intros Before j. split;[exact (proj1 (Before j))|].
  intros Stamp Key. exact (readable _ _ (proj2 (Before j) Stamp Key)).
Qed.
Lemma cached m key : Table m -> L.Slot m key.
Proof.
  intros Rows j [_ [Stamp Zero]] _. destruct (Rows j) as [_ Read].
  unfold R.cell in Read. rewrite R.base in Read. exact (Read Stamp Zero).
Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Lemma modify owner k xs f es s vs replies t :
  stops f = true -> site owner (Datatypes.S k) (Call xs f es) s ->
  evalArgs es s = Ok vs -> invoke P (exec P k) f vs s = Ok (replies,t) ->
  Table (heap s) -> Table (heap t).
Proof.
  intros Stop Path Args Call Before. apply orb_true_iff in Stop as [Leaf|Other].
  - exact (T.same _ _ _ (hidden_frame _ _ _ _ _ _ Leaf Call) Before).
  - apply orb_true_iff in Other as [Put|Clear].
    + apply String.eqb_eq in Put. subst f.
      exact (T.put _ _ _ _ _ _ Call Before
        (AguaLPendingTempMemoArgument.value _ _ _ _ _ _ _ _ _ _ Path Args)).
    + apply String.eqb_eq in Clear. subst f. exact (T.reset _ _ _ _ _ _ Call Before).
Qed.

Definition Sound n := forall c owner s r t,
  ordinaryCall owner = true -> safe c = true -> site owner n c s -> exec P n c s = Ok (r,t) ->
  Table (heap s) -> Table (heap t).
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Active Safe Path Run Seen;
    rewrite exec_unroll in Run; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact Seen.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact Seen.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (T.same _ _ _ (F.plain s a i e j v Safe Index) Seen).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Table (heap mid)).
    { refine (IHc owner s flag mid Active A (@First _ _ _ _ _ _ _ _ _ Path) _ Seen).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + refine (IHd owner mid r t Active B (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) _ After).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct value.
    + refine (IHc owner s r t Active A Chosen _ Seen). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t Active B Chosen _ Seen). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Table (heap mid)).
      { refine (IHc owner s flag mid Active Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) _ Seen).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * exact (IH (While b c) owner mid r t Active Safe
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
    unfold allowed in Safe. apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ Go (proj1 (closed _ checked _ _ Lookup) Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
        Body Seen).
    + exact (modify _ _ _ _ _ _ _ _ _ Stop Path Args Call Seen).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (T.same _ _ _ (F.packed _ a u i e value j v Safe) Seen).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ _ Run. rewrite exec_zero in Run. discriminate Run.
Qed.


Definition Valid owner c s :=
  (stops owner = true /\ silent c = true) \/
  (ordinaryCall owner = true /\ safe c = true /\ Table (heap s)).
Hypothesis Root : ordinaryCall root = true.
Hypothesis Before : Table initial.
Lemma path owner n c s : site owner n c s -> Valid owner c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k xs f args s values fd Path IH Args Lookup].
  - right. exact (conj Root (conj (proj1 (closed _ checked _ _ Lookup) Root) Before)).
  - destruct IH as [[Quiet Free]|[Go [Safe Start]]].
    + left. exact (conj Quiet (proj1 (proj1 (andb_true_iff _ _) Free))).
    + right. exact (conj Go (conj (proj1 (proj1 (andb_true_iff _ _) Safe)) Start)).
  - destruct IH as [[Quiet Free]|[Go [Safe Start]]].
    + left. exact (conj Quiet (proj2 (proj1 (andb_true_iff _ _) Free))).
    + apply andb_true_iff in Safe as [L R]. right. split;[exact Go|]. split;[exact R|].
      refine (sound (Datatypes.S k) a owner s Normal mid Go L (@First _ _ _ _ _ _ _ _ _ Path)
        _ Start). rewrite exec_unroll. exact Prefix.
  - destruct IH as [[Quiet Free]|[Go [Safe Start]]].
    + left. apply andb_true_iff in Free as [L R]. destruct value;split;assumption.
    + right. apply andb_true_iff in Safe as [L R]. split;[exact Go|]. destruct value;split;assumption.
  - exact IH.
  - destruct IH as [Quiet|[Go [Safe Start]]].
    + left. exact Quiet.
    + right. split;[exact Go|]. split;[exact Safe|].
      refine (sound (Datatypes.S k) a owner s Normal mid Go Safe
        (@LoopBody _ _ _ _ _ _ _ _ _ Path Guard) _ Start). rewrite exec_unroll. exact Body.
  - destruct IH as [[Quiet Free]|[Go [Safe Start]]].
    + left. exact (conj Free (proj2 (closed _ checked _ _ Lookup) Free)).
    + apply orb_true_iff in Safe as [Active|Other].
      * right. exact (conj Active (conj (proj1 (closed _ checked _ _ Lookup) Active) Start)).
      * left. exact (conj Other (proj2 (closed _ checked _ _ Lookup) Other)).
Qed.
Theorem slots : L.Slots root fuel actual initial.
Proof.
  intros k x es s args Path _.
  destruct (path _ _ _ _ Path) as [[Below _]|[_ [_ Rows]]];
    [discriminate Below|exact (cached _ _ Rows)].
Qed.
Theorem final replies t :
  run P fuel root actual initial = Ok (replies,t) -> Table t.
Proof.
  intro Run.
  assert (Active : G.ordinary root = true).
  { exact (proj1 (proj1 (andb_true_iff (G.ordinary root) (negb (F.modifies root))) Root)). }
  destruct (AguaLPendingWorkerGraphFlow.start _ _ _ _ _ _ Active Run)
    as (fd & r & last & Lookup & _ & Body & Back).
  pose proof (sound _ _ _ _ _ _ Root (proj1 (closed _ checked _ _ Lookup) Root)
    (@Begin _ _ _ _ _ Lookup) Body Before) as After.
  rewrite Back in After. exact After.
Qed.
End Route.
End AguaLPendingTempMemoFlow.
Print Assumptions AguaLPendingTempMemoFlow.slots AguaLPendingTempMemoFlow.final.
