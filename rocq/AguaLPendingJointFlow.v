(** Simultaneous induction on execution fuel and statement structure.
    Ordinary callees are proved with strictly smaller execution fuel.
    A successful lv_sub_int call exports its result to the caller via
    Complete. The two memo mutators restore the caller's Table using
    the concrete invocation lemmas. No hit, cache-growth, substitution
    result, or sort-key premise is supplied to this induction. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerLeafEffects AguaLPendingExprFlow
  AguaLPendingChildScope AguaLPendingChildRead AguaLPendingChildLevelSites AguaLPendingChildFlow
  AguaLPendingChildArrayData AguaLPendingChildArrayScope AguaLPendingChildArraySites
  AguaLPendingKeyScope AguaLPendingKeyEntry AguaLPendingJointScope AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingChildArrayData.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingJointFlow.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module F := AguaLPendingChildFlow.
Module A := AguaLPendingChildArrayScope.
Module K := AguaLPendingKeyScope.
Module E := AguaLPendingKeyEntry.
Module J := AguaLPendingJointScope.
Local Opaque AguaCheckerSourceProgram W U set64.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Sources : J.Names root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.

Definition Sound n := forall c owner s r t Q B R L,
  safe c = true -> site owner n c s -> D.At owner n c s -> A.At owner n c s Q B ->
  K.At owner n c s R L -> J.Info owner n c s -> C.Good (heap s) -> exec P n c s = Ok (r,t) ->
  Post (heap s) (heap t) /\ J.Table owner (heap t) /\ J.Complete n c s t /\
  A.Exit Q B r t /\ K.Exit owner R L r t.
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Q B R L Safe Path Scope Check Keys Info Seen Run;
    rewrite exec_unroll in Run; pose proof Run as Whole;
    cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Flag Last. subst t. split;[exact (identity _ Seen)|].
    split;[exact (proj1 (proj2 Info))|]. split;[intros ? ? Eq;discriminate Eq|].
    exact (conj (proj2 Check _ _ Whole (identity _ Seen)) (Keys _ _ Whole (C.identity _ Seen) (A.supply _ _ _ _ Q B Check))).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Flag Last.
    subst t. split;[exact (identity _ Seen)|].
    split;[exact (proj1 (proj2 Info))|]. split;[intros ? ? Eq;discriminate Eq|]. exact (conj (proj2 Check _ _ Whole (identity _ Seen)) (Keys _ _ Whole (C.identity _ Seen) (A.supply _ _ _ _ Q B Check))).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Flag Last. subst t.
    pose proof (F.reads _ _ (plain _ _ _ _ _ v Safe Index) Seen) as Fresh.
    pose proof (store _ a j v Seen Fresh (fun Same => proj1 Check Same v Value)) as After.
    split;[exact After|]. split.
    + exact (J.update _ _ _ _ (proj1 Info) (fun Code => J.M.plain _ _ _ _ _ v Code Index)
        (proj1 (proj2 Info)) Seen Fresh).
    + split;[intros ? ? Eq;discriminate Eq|].
      exact (conj (proj2 Check _ _ Whole After) (Keys _ _ Whole (proj1 After) (A.supply _ _ _ _ Q B Check))).
  - apply andb_true_iff in Safe as [Left Right].
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (Step : exec P (Datatypes.S k) c s = Ok (flag,mid)) by (rewrite exec_unroll;exact Prefix).
    destruct (IHc owner s flag mid (fun u => A.Scope owner k d u Q B) B
      (fun u => K.Scope owner k d u R L) L Left (@First _ _ _ _ _ _ _ _ _ Path) (proj1 Scope) Check Keys (J.first _ _ _ _ _ Info) Seen Step) as (After & Store & Completed & Continue).
    destruct flag.
    + pose proof (A.supply owner k c s (fun u => A.Scope owner k d u Q B) B Check) as Data.
      assert (Step2 : exec P (Datatypes.S k) d mid = Ok (r,t)) by (rewrite exec_unroll;exact Rest).
      destruct (IHd owner mid r t Q B R L Right (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix)
        (proj2 Scope mid Prefix (proj1 After) Data) (proj1 Continue) (proj2 Continue)
        (J.second _ _ _ _ _ _ Info Prefix Store Completed) (proj1 (proj1 After)) Step2)
        as (Last & End & _ & Done).
      split;[exact (chain _ _ _ After Last)|]. split;[exact End|].
      split;[intros ? ? Eq;discriminate Eq|exact Done].
    + injection Rest as Eq Last. subst r t. split;[exact After|]. split;[exact Store|].
      split;[intros ? ? Eq;discriminate Eq|exact Continue].
    + injection Rest as Eq Last. subst r t. split;[exact After|]. split;[exact Store|].
      split;[intros ? ? Eq;discriminate Eq|exact Continue].
  - apply andb_true_iff in Safe as [Left Right].
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    pose proof (Scope value Condition) as Child. pose proof (Check value Condition) as Selected.
    pose proof (Keys value Condition) as Choice.
    pose proof (J.branch _ _ _ _ _ _ _ Info Condition) as BranchInfo.
    destruct value.
    + destruct (IHc owner s r t Q B R L Left Chosen Child Selected Choice BranchInfo Seen
        ltac:(rewrite exec_unroll;exact Result)) as (After & End & _ & Done).
      split;[exact After|]. split;[exact End|]. split;[intros ? ? Eq;discriminate Eq|exact Done].
    + destruct (IHd owner s r t Q B R L Right Chosen Child Selected Choice BranchInfo Seen
        ltac:(rewrite exec_unroll;exact Result)) as (After & End & _ & Done).
      split;[exact After|]. split;[exact End|]. split;[intros ? ? Eq;discriminate Eq|exact Done].
  - destruct Check as (Inv & Start & Next).
    destruct Keys as (KI & Begin & StepK).
    destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (Step : exec P (Datatypes.S k) c s = Ok (flag,mid)) by (rewrite exec_unroll;exact Body).
      destruct (IHc owner s flag mid Inv Q KI R Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition)
        (D.loop owner k b c s Scope Condition) (proj1 (Next k s Start) Condition) (proj1 (StepK k s Begin) Condition)
        (J.loop _ _ _ _ _ Info) Seen Step) as (After & Store & _ & Continue).
      destruct flag.
      * assert (Again : A.At owner k (While b c) mid Q B).
        { destruct k;[exact I|]. exists Inv. exact (conj (proj1 Continue) Next). }
        assert (KAgain : K.At owner k (While b c) mid R L).
        { destruct k;[exact I|]. exists KI. exact (conj (proj2 Continue) StepK). }
        destruct (IH (While b c) owner mid r t Q B R L Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body)
          (D.again owner k b c s mid Scope Condition Body) Again KAgain
          (J.again _ _ _ _ _ _ Info Store) (proj1 (proj1 After)) Rest)
          as (Last & End & _ & Done). split;[exact (chain _ _ _ After Last)|].
        split;[exact End|]. split;[intros ? ? Eq;discriminate Eq|exact Done].
      * injection Rest as Eq Last. subst r t. split;[exact After|]. split;[exact Store|].
      split;[intros ? ? Eq;discriminate Eq|exact Continue].
      * injection Rest as Eq Last. subst r t. split;[exact After|]. split;[exact Store|].
      split;[intros ? ? Eq;discriminate Eq|exact Continue].
    + injection Result as Eq Last. subst r t.
      split;[exact (identity _ Seen)|]. split;[exact (proj1 (proj2 Info))|].
      split;[intros ? ? Eq;discriminate Eq|].
      exact (conj (proj2 (Next k s Start) Condition) (proj2 (StepK k s Begin) Condition)).
  - injection Run as Flag Last. subst t. split;[exact (identity _ Seen)|].
    split;[exact (proj1 (proj2 Info))|]. split;[intros ? ? Eq;discriminate Eq|].
    exact (conj (proj2 Check _ _ Whole (identity _ Seen)) (Keys _ _ Whole (C.identity _ Seen) (A.supply _ _ _ _ Q B Check))).
  - destruct (bind_ok Run) as [vs [Eval Result]]. injection Result as Flag Last.
    subst r t. split;[exact (identity _ Seen)|].
    split;[exact (proj1 (proj2 Info))|]. split;[intros ? ? Eq;discriminate Eq|]. split;[exact (proj2 Check _ _ Whole (identity _ Seen))|].
    exact (Keys vs Eval (J.hit _ _ _ _ Info)).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst r t.
    assert (Summary : Post (heap s) (heap mid) /\ K.Result f replies (heap mid) /\ J.Table f (heap mid)).
    { apply orb_true_iff in Safe as [Go|Stop].
      - unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
        destruct (bind_ok Call) as [[flag last] [Body Done]].
        injection Done as Replies Final. subst mid replies.
        destruct (IH (body fd) f _ _ _ A.Any A.Any (K.Tail f) (K.Tail f)
          (proj1 (closed _ checked _ _ Lookup) Go)
          (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
          (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Seen)
          (AguaLPendingChildArraySites.enter _ _ _ _ Go Lookup (proj1 Check values Args))
          (E.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Seen)
          (J.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup
            (J.available _ _ _ _ _ _ Info)) Seen Body)
          as (After & Store & _ & _ & Value). exact (conj After (conj (K.finish _ _ _ Value) Store)).
      - pose proof (E.leaf_post _ _ _ _ _ _ _ _ _ _ _ _ _ Allocate Stop Path Args Call Scope
          (proj1 Keys) Seen) as LeafPost.
        split;[exact (unchanged _ _ Seen LeafPost (A.fixed _ _ _ _ _ _ Stop Call))|]. split.
        + intro Yes. rewrite (K.leaf_returns _ Stop) in Yes. discriminate.
        + intros _. exact (J.M.same _ _ (J.M.hidden_frame _ _ _ _ _ _ (leaf_hidden _ Stop) Call)
            (J.available _ _ _ _ _ _ Info) (fun x => C.preserve _ _ x Seen LeafPost)). }
    destruct Summary as (After & Value & Store).
    assert (Final : Post (heap s) (heap (setLocs mid xs replies))) by (rewrite setLocs_heap;exact After).
    split;[exact Final|]. split.
    + intros _. rewrite setLocs_heap. exact (J.restore _ _ _ _ _ _ _ _ _ Info Args Call Seen (proj1 After) Store).
    + split;[exact (J.completed _ _ _ _ _ _ _ _ Args Call Value)|].
      exact (conj (proj2 Check _ _ Whole Final)
        (proj2 Keys _ _ _ Args Call (proj1 After) Value
          (J.name_at _ _ _ _ _ _ _ _ _ _ _ Sources Path Args))).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Flag Last. subst t.
    pose proof (F.reads _ _ (tier _ a u i e value j v Safe) Seen) as Fresh.
    pose proof (unchanged _ _ Seen Fresh (packed _ a value j v (proj1 Check))) as After.
    split;[exact After|]. split.
    + exact (J.update _ _ _ _ (proj1 Info) (fun Code => J.M.packed _ a u i e value j v Code)
        (proj1 (proj2 Info)) Seen Fresh).
    + split;[intros ? ? Eq;discriminate Eq|].
      exact (conj (proj2 Check _ _ Whole After) (Keys _ _ Whole (proj1 After) (A.supply _ _ _ _ Q B Check))).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH];[|exact (next _ IH)].
  intros c name s r t Q B R L _ _ _ _ _ _ _ Run. discriminate Run.
Qed.
End Route.
End AguaLPendingJointFlow.
Print Assumptions AguaLPendingJointFlow.sound.
