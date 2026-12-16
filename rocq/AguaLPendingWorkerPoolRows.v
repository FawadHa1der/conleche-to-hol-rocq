(** The pool subgraph has just two writing instructions outside the
    push routines. A tagged pool write can change the decoded value
    of a literal but cannot change its discriminator. A cursor commit
    affects no count. Check the entire subgraph, including division,
    recursive spn_pool and nested interners. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaExprPhysical AguaLPendingPinPushes AguaLPendingPinWrites
  AguaLPendingWorkerGraphCode AguaLPendingWorkerReadback
  AguaLPendingWorkerPushRows
  AguaCheckerSourceProgram AguaLPendingWorkerPoolFrame AguaLPendingWorkerInternerViews.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaExprPhysical AguaLPendingPinPushes AguaLPendingPinWrites
  AguaLPendingWorkerGraphCode AguaLPendingWorkerReadback
  AguaLPendingWorkerPushRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPoolRows.
Local Notation P := AguaCheckerSourceProgram.

Module Pool := AguaLPendingWorkerPoolFrame.
Module V := AguaLPendingWorkerInternerViews.
Definition insert f := String.eqb f "lit_push" || String.eqb f "ls_push".
Definition walk f := Pool.below f && negb (insert f).
Fixpoint allowed cmd := match cmd with
  | Skip | Assign _ _ | Break | Return _ | Stop _ => true
  | St64 1 (Const i) _ => X64Words.eqb i (W 0)
  | St64T 0 _ _ _ => true
  | Seq a b | Ite _ a b => allowed a && allowed b
  | While _ a => allowed a
  | Call _ f args => walk f || (insert f && V.tier_ok args)
  | _ => false
end.
Definition check (p : program) := forallb (fun e =>
  negb (walk (fst e)) || allowed (body (snd e))) p.
Lemma checked : check P = true.
Proof. vm_compute;reflexivity. Qed.
Lemma closed p : check p = true ->
  forall f fd, walk f = true -> lookup p f = Some fd -> allowed (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Good Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f key) eqn:Same.
  - apply String.eqb_eq in Same. subst f. injection Find as E. subst fd.
    rewrite Good in Head. exact Head.
  - exact (IH Tail _ _ Good Find).
Qed.
Lemma begin_at f : pool f = true -> walk f = true.
Proof.
  intro Good. unfold walk,Pool.below. rewrite Good. cbn [orb andb].
  unfold pool in Good. apply existsb_exists in Good as [g [Member Same]].
  apply String.eqb_eq in Same. subst g.
  destruct Member as [Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[Same|[]]]]]]]]]]]]]]]]; subst f; reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram W U add exec invoke set64.
Definition Rows m t := All m t /\ (Valid m -> Valid t).
Lemma refl m : Rows m m.
Proof.
  split; [intros c u Small;split;[apply Z.le_refl|intros i Live f Width;reflexivity]|trivial].
Qed.
Lemma trans m t u : Rows m t -> Rows t u -> Rows m u.
Proof.
  intros [A B] [C E]. split; [|exact (fun Tags => E (B Tags))].
  intros c tier Small.
  destruct (A c _ Small) as [N H]. destruct (C c _ Small) as [N' H'].
  split; [exact (Z.le_trans _ _ _ N N')|].
  intros i Live f Width.
  exact (eq_trans (H' i (Z.lt_le_trans _ _ _ Live N) f Width) (H i Live f Width)).
Qed.

Lemma fields m t :
  (forall c u, U u < 2 -> count (constructorSchema c) t u = count (constructorSchema c) m u) ->
  (forall c u i f, field (constructorSchema c) t u i f = field (constructorSchema c) m u i f) ->
  Rows m t.
Proof.
  intros Count Fields. split.
  - intros c u Tier. exact (proj1 (AguaLPendingWorkerPushRows.same c m t u []
      (Count c u Tier) (Fields c u))).
  - intros [Low High].
    assert (One : forall u, U u < 2 -> ValidAt m u -> ValidAt t u).
    { intros u Small Old i Inside. rewrite (Count CLit u Small) in Inside.
      destruct (Old i Inside) as [value Read].
      unfold physicalExprLiteral in Read |- *. rewrite !Fields.
      destruct (X64Words.eqb (field (constructorSchema CLit) m u i (W 0)) (W 0));
        [eexists;reflexivity|].
      destruct (X64Words.eqb (field (constructorSchema CLit) m u i (W 0)) (W 1));
        [eexists;reflexivity|discriminate Read]. }
    exact (conj (One (W 0) eq_refl Low) (One (W 1) eq_refl High)).
Qed.
Lemma cursor m v : Rows m (set64 m (tier0 1) (W 0) v).
Proof.
  apply fields.
  - intros c u Small. unfold count. apply read_word_set64_index.
    destruct (tier_small_cases _ Small) as [->| ->]; intro Eq;
      apply (f_equal U) in Eq;destruct c;vm_compute in Eq;discriminate.
  - intros c u i f. unfold field. apply read_word_set64_other.
    exact (schema_records_control _ _ (constructor_schema_wf c)).
Qed.
Lemma pool_store m u j v : Rows m (set64 m (tierA 0 u) j v).
Proof.
  apply fields.
  - intros c t Small. unfold count. apply read_word_set64_other.
    intro Eq. apply (f_equal arr) in Eq. discriminate.
  - intros c t i f. unfold field. apply read_word_set64_other.
    intro Eq. apply (f_equal arr) in Eq. destruct c;discriminate.
Qed.

Lemma inserted c k u tail s replies t :
  Covered c -> U u < 2 ->
  invoke P (exec P k) (procedure c) (u :: tail) s = Ok (replies,t) ->
  Rows (heap s) (heap t).
Proof.
  intros Family Small Run.
  pose proof (AguaLPendingPinPushes.frame c _ _ _ _ _ Run) as Frame.
  pose proof (AguaLPendingWorkerPushRows.push c k _ _ _ _ _ Family Small Run) as New.
  exact (conj (all_rows _ _ _ _ Frame New) (tags _ _ _ _ Frame New)).
Qed.
Definition Sound k := forall cmd s r t, allowed cmd = true ->
  exec P k cmd s = Ok (r,t) -> Rows (heap s) (heap t).

Local Transparent invoke.
Lemma call k f args s vs t : Sound k -> walk f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Rows (heap s) (heap t).
Proof.
  intros Step Good Run. unfold invoke in Run.
  destruct (lookup P f) as [fd|] eqn:Lookup; [|discriminate].
  destruct (bind_ok Run) as [[r u] [Body Result]]. injection Result as Values Final. subst t.
  exact (Step _ _ _ _ (closed _ checked _ _ Good Lookup) Body).
Qed.

Local Opaque invoke.
Lemma next k : Sound k -> forall cmd s r t, allowed cmd = true ->
  step P (exec P k) cmd s = Ok (r,t) -> Rows (heap s) (heap t).
Proof.
  intros IH cmd. induction cmd as
    [|x e|a i e|a i e|a IHa b IHb|test a IHa b IHb|test a IHa| |es|xs f args
    |e|g e|a u i e|dest di source si n|dest di source si n|x source i e classes|a u i e];
    intros s r t Safe Run; cbn [allowed] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. exact (refl _).
  - destruct (bind_ok Run) as [v [_ Result]]. injection Result as Signal Last.
    subst t. exact (refl _).
  - destruct a as [|[|a]];try discriminate Safe. destruct i;try discriminate Safe.
    change (X64Words.eqb w (W 0) = true) in Safe. apply X64Words.eqb_spec in Safe. subst w. cbn [evalE bind] in Run.
    destruct (bind_ok Run) as [v [_ Result]].
    destruct (bound (W 0) (words (heap s) (tier0 1))); [|discriminate Result].
    injection Result as Signal Last. subst t. exact (cursor _ _).
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [[signal mid] [First Rest]].
    pose proof (IHa _ _ _ A First) as Before. destruct signal.
    + exact (trans _ _ _ Before (IHb _ _ _ B Rest)).
    + injection Rest as Signal Last. subst t. exact Before.
    + injection Rest as Signal Last. subst t. exact Before.
  - apply andb_true_iff in Safe as [A B].
    destruct (bind_ok Run) as [b0 [_ Branch]].
    destruct b0; [exact (IHa _ _ _ A Branch)|exact (IHb _ _ _ B Branch)].
  - destruct (bind_ok Run) as [b0 [_ Branch]]. destruct b0.
    + destruct (bind_ok Branch) as [[signal mid] [Body Rest]].
      pose proof (IHa _ _ _ Safe Body) as Before. destruct signal.
      * exact (trans _ _ _ Before (IH (While test a) mid r t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact Before.
      * injection Rest as Signal Last. subst t. exact Before.
    + injection Branch as Signal Last. subst t. exact (refl _).
  - injection Run as Signal Last. subst t. exact (refl _).
  - destruct (bind_ok Run) as [vs [_ Result]]. injection Result as Signal Last.
    subst t. exact (refl _).
  - destruct (bind_ok Run) as [values [Args Rest]].
    destruct (bind_ok Rest) as [[replies mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [Walk|Push].
    + exact (call _ _ _ _ _ _ IH Walk Call).
    + apply andb_true_iff in Push as [Name Tier].
      destruct (V.argument _ _ _ Tier Args) as (u & tail & Eq & Small). subst values.
      unfold insert in Name. apply orb_true_iff in Name as [A|A]; apply String.eqb_eq in A; subst f.
      * exact (inserted CLit _ _ _ _ _ _ (or_introl eq_refl) Small Call).
      * exact (inserted CLevels _ _ _ _ _ _ (or_intror eq_refl) Small Call).
  - destruct (bind_ok Run) as [v [_ Err]]. discriminate Err.
  - destruct a;[|discriminate Safe].
    destruct (bind_ok Run) as [value [_ Rest0]]. destruct (bind_ok Rest0) as [j [_ Rest1]].
    destruct (bind_ok Rest1) as [v [_ Result]].
    destruct (bound j (words (heap s) (tierA 0 value)));[|discriminate Result].
    injection Result as Signal Last. subst t. exact (pool_store _ _ _ _).
Qed.

Lemma sound k : Sound k.
Proof.
  induction k as [|k IH]; intros cmd s r t Safe Run.
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run. exact (next k IH _ _ _ _ Safe Run).
Qed.
Theorem rows k f args s vs t : pool f = true ->
  invoke P (exec P k) f args s = Ok (vs,t) -> Rows (heap s) (heap t).
Proof. intro Good. exact (call k _ _ _ _ _ (sound k) (begin_at _ Good)). Qed.
End AguaLPendingWorkerPoolRows.
