(** Fuel-bounded call closure for the two recursor checks. Ordinary
    statements may loop and recurse. Every workspace store is delegated
    to a separately verified writer at the arity of the actual call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLInlineBody.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwRecPlan.

Local Opaque AguaCheckerSourceProgram W U add sub mul.

Section Closure.
Variable gate : string -> nat -> bool.

Fixpoint fits c :=
  match c with
  | Skip | Assign _ _ | Return _ | Stop _ => true
  | Seq x y | Ite _ x y => fits x && fits y
  | While _ x => fits x
  | Call _ name args => gate name (List.length args)
  | _ => false
  end.

Definition Below fuel :=
  forall k, (k < fuel)%nat -> forall name args m vs t,
    gate name (List.length args) = true ->
    run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
    Grows m t.

Lemma lower k : Below (Datatypes.S k) -> Below k.
Proof. intros Ready l Lt. exact (Ready l ltac:(lia)). Qed.

Lemma called fuel k name args m vs t :
  Below fuel -> (k < fuel)%nat ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
  gate name (List.length args) = true -> Grows m t.
Proof. intros Ready Lt Run Safe. exact (Ready k Lt name args m vs t Safe Run). Qed.

Lemma invoke_small k name args s vs t :
  Below (Datatypes.S k) -> gate name (List.length args) = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (vs,t) -> Grows (heap s) (heap t).
Proof.
  intros Ready Safe Run. rewrite invoke_from_run in Run.
  destruct (run AguaCheckerSourceProgram k name args (heap s))
    as [[ws after]|err] eqn:Action; [|discriminate].
  injection Run as Result Last. subst t.
  exact (Ready k ltac:(lia) name args _ _ _ Safe Action).
Qed.

Definition Sound k :=
  forall c s sig t, fits c = true ->
    exec AguaCheckerSourceProgram k c s = Ok (sig,t) ->
    Grows (heap s) (heap t).

Lemma single k :
  Sound k -> Below (Datatypes.S k) -> forall c s sig t, fits c = true ->
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
    Grows (heap s) (heap t).
Proof.
  intros Loop IH c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|gg e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s sig t Safe Run; cbn [fits] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [v [_ Result]].
    injection Result as Signal Last. subst t. apply refl.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [[flag mid] [First Rest]].
    pose proof (IHc s flag mid C First) as Grow.
    destruct flag.
    + exact (chain _ _ _ Grow (IHd mid sig t D Rest)).
    + injection Rest as Signal Last. subst t. exact Grow.
    + injection Rest as Signal Last. subst t. exact Grow.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + exact (IHc s sig t C Branch).
    + exact (IHd s sig t D Branch).
  - destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + destruct (bind_ok Branch) as [[flag mid] [First Rest]].
      pose proof (IHc s flag mid Safe First) as Grow. destruct flag.
      * exact (chain _ _ _ Grow (Loop (While b c) mid sig t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact Grow.
      * injection Rest as Signal Last. subst t. exact Grow.
    + injection Branch as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [vs [_ Result]].
    injection Result as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [vs [Args Rest]].
    destruct (bind_ok Rest) as [[ws mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    rewrite <- (@AguaLInlineBody.eval_args_length args s vs Args) in Safe.
    exact (invoke_small k f vs s ws mid IH Safe Call).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.

Lemma sound k : Below k -> Sound k.
Proof.
  induction k as [|k IH]; intros Ready c s sig t Good Run.
  - discriminate.
  - rewrite exec_unroll in Run. exact (single k (IH (lower _ Ready)) Ready c s sig t Good Run).
Qed.

Lemma step_sound k :
  Below (Datatypes.S k) -> forall c s sig t, fits c = true ->
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
    Grows (heap s) (heap t).
Proof. intro Ready. exact (single k (sound _ (lower _ Ready)) Ready). Qed.

Definition check (driver : string -> bool) (p : program) :=
  forallb (fun e => negb (driver (fst e)) || fits (body (snd e))) p.
Lemma closed driver p :
  check driver p = true -> forall name fd, driver name = true ->
  lookup p name = Some fd -> fits (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Lemma ordinary driver k name args m vs t :
  check driver AguaCheckerSourceProgram = true ->
  Below k -> driver name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  intros Good Ready Driver Run.
  pose proof (from_run _ _ _ _ _ _ Run) as Inv.
  destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Lookup.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Inv) as (sig & last & Body & _ & Final).
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    exact (sound k Ready (body fd) (State m (localsInit args)) sig last
      (closed _ _ Good _ _ Driver Lookup) Body).
  - unfold invoke in Inv. rewrite Lookup in Inv. discriminate.
Qed.

End Closure.

End AguaLPendingIwRecPlan.
Print Assumptions AguaLPendingIwRecPlan.step_sound
  AguaLPendingIwRecPlan.ordinary.
