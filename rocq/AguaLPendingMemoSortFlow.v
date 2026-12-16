(** Prefix preservation of the cache. Only successful calls of
    ilpl_put require evidence for the stored value. The growth premise
    refers to physical-level readback, with no memo or key premise. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortRows AguaLPendingMemoSortHits AguaLPendingMemoSortPath
  AguaLPendingMemoSortFrame AguaLPendingMemoSortPut AguaLPendingMemoSortClear
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingLqPath AguaLPendingWorkerGraphEffects AguaLPendingMemoSortRows
  AguaLPendingMemoSortFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortFlow.
Local Notation P := AguaCheckerSourceProgram.
Module F := AguaLPendingMemoSortFrame.
Module G := AguaLPendingWorkerGraphCode.
Local Opaque AguaCheckerSourceProgram W U exec invoke set64.
Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Growth := forall owner k c s r t,
  ordinaryCall owner = true -> safe c = true -> site owner (Datatypes.S k) c s ->
  step P (exec P k) c s = Ok (r,t) -> Grow (heap s) (heap t).
Definition Values := forall owner k xs es s vs replies t,
  site owner (Datatypes.S k) (Call xs "ilpl_put" es) s ->
  evalArgs es s = Ok vs -> invoke P (exec P k) "ilpl_put" vs s = Ok (replies,t) ->
  Readable (heap s) (localsInit vs 2).
Hypothesis More : Growth.
Hypothesis Read : Values.

Lemma modify owner k xs f es s vs replies t :
  stops f = true -> site owner (Datatypes.S k) (Call xs f es) s ->
  evalArgs es s = Ok vs -> invoke P (exec P k) f vs s = Ok (replies,t) ->
  Table (heap s) -> Grow (heap s) (heap t) -> Table (heap t).
Proof.
  intros Stop Path Args Call Before After. apply orb_true_iff in Stop as [Leaf|Other].
  - exact (same _ _ (hidden_frame _ _ _ _ _ _ Leaf Call) Before After).
  - apply orb_true_iff in Other as [Put|Clear].
    + apply String.eqb_eq in Put. subst f. exact (AguaLPendingMemoSortPut.put _ _ _ _ _ Call Before
        (Read _ _ _ _ _ _ _ _ Path Args Call) After).
    + apply String.eqb_eq in Clear. subst f.
      exact (AguaLPendingMemoSortClear.reset _ _ _ _ _ Call (fun j => proj1 (Before j))).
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
    rewrite exec_unroll in Run; pose proof (More _ _ _ _ _ _ Active Safe Path Run) as Frame; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact Seen.
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact Seen.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (same _ _ (F.plain _ _ _ _ _ v Safe Index) Seen Frame).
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
    injection Result as Signal Last. subst t. rewrite setLocs_heap in Frame |- *.
    unfold allowed in Safe. apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ Go (proj1 (closed _ checked _ _ Lookup) Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
        Body Seen).
    + exact (modify _ _ _ _ _ _ _ _ _ Stop Path Args Call Seen Frame).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (same _ _ (F.packed _ a u i e value j v Safe) Seen Frame).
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
Theorem entries : AguaLPendingMemoSortPath.Entries root fuel actual initial.
Proof.
  intros k s Path. destruct (path _ _ _ _ Path) as [[Hidden _]|[_ [_ Here]]].
  - discriminate Hidden.
  - exact (cached _ Here).
Qed.
Theorem hits : AguaLPendingMemoSortHits.Hits root fuel actual initial.
Proof. exact (AguaLPendingMemoSortPath.hits _ _ _ _ entries). Qed.
End Route.
End AguaLPendingMemoSortFlow.
Print Assumptions AguaLPendingMemoSortFlow.hits.
