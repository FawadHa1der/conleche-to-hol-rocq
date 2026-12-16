(** Ordinary code preserves both high slice tables and the cursor.
    Check every call site against the actual generated program, including
    the exact arities of pool operations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaPool
  AguaLPendingLqPath AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLPendingWorkerGraphCode AguaLPendingWorkerLeaves AguaLPendingPoolSites
  AguaLPendingWorkerPoolPayload AguaLHeapUpdateDomains.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaPool
  AguaLPendingLqPath AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighFlow.
Local Notation P := AguaCheckerSourceProgram.

Module G := AguaLPendingWorkerGraphCode.
Module H := AguaLPendingWorkerPoolPayload.
Module Wk := AguaLPendingWorkerLeaves.
Module Sites := AguaLPendingPoolSites.
Definition valid f (args : list expr) :=
  (G.interner f && negb (String.eqb f "intern_ls")) ||
  (G.pool f && Nat.eqb (List.length args) (Sites.arity f)).
Fixpoint safe c := match c with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 _ _ _ | St32T _ _ _ _ => G.writes c && Wk.accepts Sites.rules c
  | Seq a b | Ite _ a b => safe a && safe b
  | While _ a => safe a
  | Call _ f args => G.ordinary f || valid f args
  | _ => false
  end.
Definition check (p:program) := forallb (fun e =>
  negb (G.ordinary (fst e)) || safe (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : check p = true -> forall f fd, lookup p f = Some fd ->
  G.ordinary f = true -> safe (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program owner fd Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb owner key) eqn:E.
  - apply String.eqb_eq in E. subst owner. injection Lookup as Same. subst fd.
    intro Yes. rewrite Yes in Head. exact Head.
  - exact (IH Tail owner fd Lookup).
Qed.
Local Opaque AguaCheckerSourceProgram U W set64.
Lemma basic m t :
  (forall c, StoreReadFrame (constructorSchema c) m t) ->
  Wk.Still Sites.rules m t -> NoChange m t.
Proof.
  intros All Keep. split; [split;apply same_frame;apply All|exact (proj1 Keep)].
Qed.

Section Route.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation site := (Reach root fuel actual initial).

Definition Leaves :=
  forall owner k outputs f args s values replies t,
    valid f args = true ->
    site owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    invoke P (exec P k) f values s = Ok (replies,t) ->
    H.Bounded (heap s) -> H.Bounded (heap t).

Hypothesis Support : Leaves.
Definition Sound n := forall c owner s r t,
  safe c = true -> site owner n c s ->
  exec P n c s = Ok (r,t) ->
  H.Bounded (heap s) -> H.Bounded (heap t).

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
    apply andb_true_iff in Safe as [Writes Away].
    exact (keep _ _ (basic _ _ (proj1 (G.plain s a i e j v Writes Index))
      (Wk.plain Sites.rules s a i j v Away Index)) Seen).
  - apply andb_true_iff in Safe as [A B]. destruct (bind_ok Run) as [[flag mid] [Prefix Rest]].
    assert (After : H.Bounded (heap mid)).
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
      assert (After : H.Bounded (heap mid)).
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
      exact (IH (body fd) f _ _ _ (closed _ checked _ _ Lookup Go)
        (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Path Args Lookup) Body Seen).
    + exact (Support _ _ _ _ _ _ _ _ _ Stop Path Args Call Seen).
  - destruct (bind_ok Run) as [v [_ ErrorCase]]. discriminate ErrorCase.
  - destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct ((U j / 2 <? Z.of_nat (List.length (words (heap s) (tierA a value))))%Z);
      [|discriminate Result].
    injection Result as Signal Last. subst t.
    apply andb_true_iff in Safe as [Writes Away].
    exact (keep _ _ (basic _ _ (proj1 (G.tier (heap s) a u i e value j v Writes))
      (Wk.tier Sites.rules a value _ _ Away (AguaLHeapUpdateDomains.set32_heap_update _ _ _ _))) Seen).
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; [|exact (next _ IH)].
  intros c name s r t _ _ Run. discriminate Run.
Qed.

Theorem end_state replies t :
  G.ordinary root = true -> H.Bounded initial -> run P fuel root actual initial = Ok (replies,t) ->
  H.Bounded t.
Proof.
  intros Allowed Start Run. unfold run in Run.
  destruct (bind_ok Run) as [[vs result] [Call Ret]]. injection Ret as Eq Final. subst t.
  unfold invoke in Call. destruct (lookup P root) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Call) as [[flag last] [Body Done]]. injection Done as Values Last. subst result.
  exact (sound fuel (body fd) root (State initial (localsInit actual)) flag last
    (closed _ checked _ _ Lookup Allowed) (@Begin _ _ _ _ _ Lookup) Body Start).
Qed.
End Route.
End AguaLPendingHighFlow.
