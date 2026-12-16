(** Run the graph, sort, level-child and array arguments simultaneously.
    The continuation of each elementary instruction is justified only
    after its actual execution and preservation have been established. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingWorkerLeafEffects AguaLPendingExprFlow
  AguaLPendingChildScope AguaLPendingChildRead AguaLPendingChildLevelSites AguaLPendingChildFlow
  AguaLPendingChildArrayData AguaLPendingChildArrayScope AguaLPendingChildArraySites
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLPendingGraphState AguaLPendingLqPath AguaLPendingWorkerGraphCode
  AguaLPendingChildArrayData.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingChildArrayFlow.
Local Notation P := AguaCheckerSourceProgram.
Module C := AguaLPendingChildRead.
Module D := AguaLPendingChildScope.
Module F := AguaLPendingChildFlow.
Module A := AguaLPendingChildArrayScope.
Local Opaque AguaCheckerSourceProgram W U set64.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).
Hypothesis Keys : AguaLPendingExprFlow.Keys root fuel actual initial.
Hypothesis Allocate : AguaLPendingWorkerLeafEffects.Pools root fuel actual initial.

Definition Sound n := forall c owner s r t Q B,
  safe c = true -> site owner n c s -> D.At owner n c s -> A.At owner n c s Q B ->
  C.Good (heap s) -> exec P n c s = Ok (r,t) ->
  Post (heap s) (heap t) /\ A.Exit Q B r t.
Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Q B Safe Path Scope Check Seen Run;
    rewrite exec_unroll in Run; pose proof Run as Whole;
    cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Flag Last. subst t. split;[exact (identity _ Seen)|].
    exact (proj2 Check _ _ Whole (identity _ Seen)).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Flag Last.
    subst t. split;[exact (identity _ Seen)|]. exact (proj2 Check _ _ Whole (identity _ Seen)).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [Value Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Flag Last. subst t.
    pose proof (F.reads _ _ (plain _ _ _ _ _ v Safe Index) Seen) as Fresh.
    pose proof (store _ a j v Seen Fresh (fun Same => proj1 Check Same v Value)) as After.
    exact (conj After (proj2 Check _ _ Whole After)).
  - apply andb_true_iff in Safe as [Left Right].
    destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (Step : exec P (Datatypes.S k) c s = Ok (flag,mid)) by (rewrite exec_unroll;exact Prefix).
    destruct (IHc owner s flag mid (fun u => A.Scope owner k d u Q B) B
      Left (@First _ _ _ _ _ _ _ _ _ Path) (proj1 Scope) Check Seen Step) as [After Continue].
    destruct flag.
    + pose proof (A.supply owner k c s (fun u => A.Scope owner k d u Q B) B Check) as Data.
      assert (Step2 : exec P (Datatypes.S k) d mid = Ok (r,t)) by (rewrite exec_unroll;exact Rest).
      destruct (IHd owner mid r t Q B Right (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix)
        (proj2 Scope mid Prefix (proj1 After) Data) Continue (proj1 (proj1 After)) Step2)
        as [Last Done]. exact (conj (chain _ _ _ After Last) Done).
    + injection Rest as Eq Last. subst r t. exact (conj After Continue).
    + injection Rest as Eq Last. subst r t. exact (conj After Continue).
  - apply andb_true_iff in Safe as [Left Right].
    destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    pose proof (Scope value Condition) as Child. pose proof (Check value Condition) as Selected.
    destruct value.
    + refine (IHc owner s r t Q B Left Chosen Child Selected Seen _). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t Q B Right Chosen Child Selected Seen _). rewrite exec_unroll. exact Result.
  - destruct Check as (Inv & Start & Next).
    destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (Step : exec P (Datatypes.S k) c s = Ok (flag,mid)) by (rewrite exec_unroll;exact Body).
      destruct (IHc owner s flag mid Inv Q Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition)
        (D.loop owner k b c s Scope Condition) (proj1 (Next k s Start) Condition) Seen Step)
        as [After Continue].
      destruct flag.
      * assert (Again : A.At owner k (While b c) mid Q B).
        { destruct k;[exact I|]. exists Inv. exact (conj Continue Next). }
        destruct (IH (While b c) owner mid r t Q B Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body)
          (D.again owner k b c s mid Scope Condition Body) Again (proj1 (proj1 After)) Rest)
          as [Last Done]. exact (conj (chain _ _ _ After Last) Done).
      * injection Rest as Eq Last. subst r t. exact (conj After Continue).
      * injection Rest as Eq Last. subst r t. exact (conj After Continue).
    + injection Result as Eq Last. subst r t.
      exact (conj (identity _ Seen) (proj2 (Next k s Start) Condition)).
  - injection Run as Flag Last. subst t. split;[exact (identity _ Seen)|].
    exact (proj2 Check _ _ Whole (identity _ Seen)).
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Flag Last.
    subst t. split;[exact (identity _ Seen)|]. exact (proj2 Check _ _ Whole (identity _ Seen)).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t.
    assert (After : Post (heap s) (heap (setLocs mid xs replies))).
    { rewrite setLocs_heap. apply orb_true_iff in Safe as [Go|Stop].
      - unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
        destruct (bind_ok Call) as [[flag last] [Body Done]].
        injection Done as Replies Final. subst mid.
        exact (proj1 (IH (body fd) f _ _ _ A.Any A.Any (proj1 (closed _ checked _ _ Lookup) Go)
          (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
          (AguaLPendingChildLevelSites.enter _ _ _ (State (heap s) (localsInit values)) Go Lookup Seen)
          (AguaLPendingChildArraySites.enter _ _ _ _ Go Lookup (proj1 Check values Args)) Seen Body)).
      - exact (unchanged _ _ Seen
          (F.leaf_post _ _ _ _ Keys Allocate _ _ _ _ _ _ _ _ _ Stop Path Args Call Scope Seen)
          (A.fixed _ _ _ _ _ _ Stop Call)). }
    exact (conj After (proj2 Check _ _ Whole After)).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Flag Last. subst t.
    pose proof (F.reads _ _ (tier _ a u i e value j v Safe) Seen) as Fresh.
    pose proof (unchanged _ _ Seen Fresh (packed _ a value j v (proj1 Check))) as After.
    exact (conj After (proj2 Check _ _ Whole After)).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH];[|exact (next _ IH)].
  intros c name s r t Q B _ _ _ _ _ Run. discriminate Run.
Qed.
End Route.
End AguaLPendingChildArrayFlow.
Print Assumptions AguaLPendingChildArrayFlow.sound.
