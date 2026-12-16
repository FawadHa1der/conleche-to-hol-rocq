(** Simultaneous preservation along safe prefixes with the appropriate
    entry scope. Only four callers require externally supplied children.
    The new scope is regenerated on each ordinary call from the current
    observation. Adapted from AguaLPendingWorkerGraphFlow. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerInternerFrame AguaLPendingWorkerLeafEffects
  AguaLPendingWorkerPoolFrame AguaLPendingWorkerInterns
  AguaLPendingWorkerLevelSites AguaLPendingPinFootprint AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaSchemas AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow
  AguaLPendingWorkerInternerFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLevelFlow.
Local Notation P := AguaCheckerSourceProgram.
Module S := AguaLPendingWorkerLevelSites.
Module E := AguaLPendingWorkerLeafEffects.
Module Iw := AguaLPendingWorkerInterns.
Local Opaque AguaCheckerSourceProgram U W set64.

Lemma head owner k a b s :
  S.At owner (Datatypes.S k) (Seq a b) s -> S.At owner (Datatypes.S k) a s.
Proof. intros [Ask|Scope]; [left;exact Ask|right;exact (proj1 Scope)]. Qed.
Lemma tail owner k a b s mid :
  S.At owner (Datatypes.S k) (Seq a b) s ->
  step P (exec P k) a s = Ok (Normal,mid) -> S.At owner (Datatypes.S k) b mid.
Proof. intros [Ask|Scope] Run; [left;exact Ask|right;exact (proj2 Scope mid Run)]. Qed.
Lemma branch owner k test a b s :
  S.At owner (Datatypes.S k) (Ite test a b) s ->
  S.At owner (Datatypes.S k) a s /\ S.At owner (Datatypes.S k) b s.
Proof.
  intros [Ask|Scope]; [split;left;exact Ask|].
  exact (conj (or_intror (proj1 Scope)) (or_intror (proj2 Scope))).
Qed.
Lemma loop owner k test a s :
  S.At owner (Datatypes.S k) (While test a) s -> S.At owner (Datatypes.S k) a s.
Proof. intros [Ask|Scope]; [left;exact Ask|right;exact (S.trivial _ _ _ Scope)]. Qed.
Lemma again owner k test a s mid :
  S.At owner (Datatypes.S k) (While test a) s -> S.At owner k (While test a) mid.
Proof. intros [Ask|Scope]; [left;exact Ask|right;destruct k;[exact I|exact Scope]]. Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Inputs :=
  forall owner k outputs c args s values replies t,
    S.needed owner = true ->
    (c = CSucc \/ c = CMax \/ c = CIMax) ->
    site owner (Datatypes.S k) (Call outputs (intern c) args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) (intern c) values s = Ok (replies,t) ->
    forall x, In x values -> E.Present (heap s) x.
Hypothesis Read : Inputs.
Hypothesis Allocate : E.Pools root fuel actual initial.

Lemma children owner k outputs c args s values replies t :
  (c = CSucc \/ c = CMax \/ c = CIMax) ->
  site owner (Datatypes.S k) (Call outputs (intern c) args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) (intern c) values s = Ok (replies,t) ->
  S.At owner (Datatypes.S k) (Call outputs (intern c) args) s ->
  forall x, In x values -> E.Present (heap s) x.
Proof.
  intros Kind Path Args Run [Needed|Scope].
  - exact (Read _ _ _ _ _ _ _ _ _ Needed Kind Path Args Run).
  - refine (Scope _ values Args). destruct Kind as [Eq|[Eq|Eq]];subst c;reflexivity.
Qed.

Lemma effect owner k outputs f args s values replies t :
  leaf f = true -> site owner (Datatypes.S k) (Call outputs f args) s ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) f values s = Ok (replies,t) ->
  S.At owner (Datatypes.S k) (Call outputs f args) s ->
  forall y, Observed y (heap s) -> Advance y (heap t).
Proof.
  intros Select Path Args Call Scope.
  unfold leaf in Select. apply orb_true_iff in Select as [Main|Other].
  - destruct (cover _ Main) as (c & Good & Equal). subst f.
    pose proof (AguaLPendingWorkerInternerFrame.size c _ _ _ _ _ _ _ _ _ _ Path Args) as Size.
    refine (E.complete c k values s replies t Good Size Call _).
    destruct (AguaLPendingPinFootprint.cases c CZero) as [Same|Zero]; [subst c;exact I|].
    destruct (AguaLPendingPinFootprint.cases c CParam) as [Same|Param]; [subst c;exact I|].
    destruct (Iw.partition _ Good Zero Param) as [Family|Level].
    + exact (Iw.records _ _ _ _ _ _ Family Call).
    + exact (Iw.levels _ _ _ _ Level Size
        (children _ _ _ _ _ _ _ _ _ Level Path Args Call Scope)).
  - exact (AguaLPendingWorkerPoolFrame.preserved _ _ _ _ _ _ Other Call
      (Allocate _ _ _ _ _ _ _ _ _ Other Path Args Call)).
Qed.
Definition Sound n := forall c owner s r t,
  safe c = true -> site owner n c s -> S.At owner n c s ->
  exec P n c s = Ok (r,t) ->
  forall y, Observed y (heap s) -> Advance y (heap t).

Lemma next k : Sound k -> Sound (Datatypes.S k).
Proof.
  intros IH c. induction c as
    [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a u i e];
    intros owner s r t Safe Path Scope Run y Seen;
    rewrite exec_unroll in Run; cbn [safe] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (stay _ _ (AguaLPendingGraphState.read _ _ _ (plain _ _ _ _ _ v Safe Index) Seen)).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : Advance y (heap mid)).
    { refine (IHc owner s flag mid A (@First _ _ _ _ _ _ _ _ _ Path) (head _ _ _ _ _ Scope) _ y Seen).
      rewrite exec_unroll. exact Prefix. }
    destruct flag.
    + destruct After as (z & Middle & Grow).
      refine (prior _ _ _ Grow (IHd owner mid r t B
        (@Second _ _ _ _ _ _ _ _ _ _ Path Prefix) (tail _ _ _ _ _ _ Scope Prefix) _ z Middle)).
      rewrite exec_unroll. exact Rest.
    + injection Rest as Signal Last. subst t. exact After.
    + injection Rest as Signal Last. subst t. exact After.
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [value [Condition Result]].
    pose proof (@Branch _ _ _ _ _ _ _ _ _ _ _ Path Condition) as Chosen.
    destruct (branch _ _ _ _ _ _ Scope) as [Left Right]. destruct value.
    + refine (IHc owner s r t A Chosen Left _ y Seen). rewrite exec_unroll. exact Result.
    + refine (IHd owner s r t B Chosen Right _ y Seen). rewrite exec_unroll. exact Result.
  - destruct (bind_ok Run) as [value [Condition Result]]. destruct value.
    + destruct (bind_ok Result) as [[flag mid] [Body Rest]].
      assert (After : Advance y (heap mid)).
      { refine (IHc owner s flag mid Safe (@LoopBody _ _ _ _ _ _ _ _ _ Path Condition) (loop _ _ _ _ _ Scope) _ y Seen).
        rewrite exec_unroll. exact Body. }
      destruct flag.
      * destruct After as (z & Middle & Grow).
        exact (prior _ _ _ Grow (IH (While b c) owner mid r t Safe
          (@Iterate _ _ _ _ _ _ _ _ _ _ Path Condition Body) (again _ _ _ _ _ mid Scope) Rest z Middle)).
      * injection Rest as Signal Last. subst t. exact After.
      * injection Rest as Signal Last. subst t. exact After.
    + injection Result as Signal Last. subst t. exact (stay _ _ Seen).
  - injection Run as Signal Last. subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. exact (stay _ _ Seen).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Go|Stop].
    + unfold invoke in Call. destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
      destruct (bind_ok Call) as [[flag last] [Body Done]].
      injection Done as Replies Final. subst mid.
      exact (IH (body fd) f _ _ _ (proj1 (closed _ checked _ _ Lookup) Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup)
        (S.enter _ _ _ (State (heap s) (localsInit values)) y Go Lookup Seen) Body y Seen).
    + exact (effect _ _ _ _ _ _ _ _ _ Stop Path Args Call Scope y Seen).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    exact (stay _ _ (AguaLPendingGraphState.read _ _ _ (tier _ a u i e value j v Safe) Seen)).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ _ Run. discriminate Run.
Qed.

End Route.
End AguaLPendingWorkerLevelFlow.
