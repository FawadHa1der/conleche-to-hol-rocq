(** Even routines that fill an older IW allocation cannot roll its
    frontier back. Of the writers to CTL[200], only iw_alloc and
    strip_pis are reachable in this subgraph. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLIwAlloc AguaLIwAllocFrame AguaLProtectedControlCell AguaLPendingIwStrip
  AguaLPendingBlockPrepare.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLIwAlloc AguaLIwAllocFrame AguaLProtectedControlCell.
Module AguaLPendingIwMonotone.

Definition allowed name := negb (existsb (String.eqb name)
  ["check";"check_a";"check_b";"check_block";"check_block_rec";"check_block_tail";
   "check_block_tail_rec";"check_decl";"check_ind_decl";"check_pending";"check_pending_go";
   "check_pending_next";"check_value_group";"class_recs_rules_ok";"class_recs_rules_ok_go";
   "class_rule_ok";"class_rules_ok";"class_rules_ok_one";"gen_rec_check";"install_decl_step";
   "install_fold_go";"install_fold_next";"install_step";"install_step_go";"iw_reset";"strip_lams"]).
Definition special name := String.eqb name "iw_alloc" || String.eqb name "strip_pis".
Definition fits := controlSafeb (W 200) allowed.
Definition check (p : program) := forallb (fun e =>
  (negb (allowed (fst e)) || special (fst e)) || fits (body (snd e))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd,
  allowed name = true -> special name = false -> lookup p name = Some fd ->
  fits (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Plain Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes,Plain in Head. exact Head.
  - exact (IH Tail name fd Yes Plain Find).
Qed.
Local Opaque AguaCheckerSourceProgram U W add mul.

Lemma alloc_args k args s ws t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "iw_alloc" args s = Ok (ws,t) -> top (heap s) <= top (heap t).
Proof.
  intro Run.
  assert (Lookup : lookup AguaCheckerSourceProgram "iw_alloc" = Some exactIwAlloc)
    by exact iw_alloc_code.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run) as (sig & last & Body & _ & Final).
  subst t. destruct k as [|k]; [discriminate|].
  change (step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    iwAllocBody (State (heap s) (localsInit args)) = Ok (sig,last)) in Body.
  destruct (iw_alloc_body _ _ _ _ _ Body) as (base & Base & _ & End & _ & Safe & Header).
  cbn [heap locals] in Base,End,Safe,Header. cbn [heap]. unfold top.
  rewrite End, (iw_alloc_new_frontier _ _ _ Header Safe), <- Base.
  pose proof (U_range (localsInit args 0%nat)). lia.
Qed.

Definition blocked (_ : string) := false.
Lemma atomic k c s sig t :
  controlSafeb (W 200) blocked c = true ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
  top (heap s) <= top (heap t).
Proof.
  intros Safe Run.
  assert (Closed : ControlClosed (W 200) blocked AguaCheckerSourceProgram).
  { intros name fd F. discriminate F. }
  pose proof (exec_control_preserved (W 200) blocked AguaCheckerSourceProgram (Datatypes.S k)
    Closed c s sig t Safe Run) as Ctl.
  unfold ControlPreserved in Ctl. unfold top. rewrite Ctl. apply Z.le_refl.
Qed.

Definition Sound k :=
  forall c s sig t, fits c = true ->
    exec AguaCheckerSourceProgram k c s = Ok (sig,t) -> top (heap s) <= top (heap t).

Lemma call k name args s ws t :
  Sound k -> allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (ws,t) -> top (heap s) <= top (heap t).
Proof.
  intros IH Yes Run. destruct (special name) eqn:Writer.
  - unfold special in Writer. apply orb_true_iff in Writer as [Alloc|Strip].
    + apply String.eqb_eq in Alloc. subst name. exact (alloc_args _ _ _ _ _ Run).
    + apply String.eqb_eq in Strip. subst name. rewrite invoke_from_run in Run.
      destruct (run AguaCheckerSourceProgram k "strip_pis" args (heap s))
        as [[rs after]|err] eqn:Exec; [|discriminate].
      injection Run as Result Last. subst t.
      exact (proj1 (AguaLPendingIwStrip.strip _ _ _ _ _ Exec)).
  - destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Find.
    + destruct (@invoke_body _ _ _ _ _ _ _ _ Find Run) as (sig & last & Body & _ & Final).
      subst t. exact (IH (body fd) (State (heap s) (localsInit args)) sig last
        (closed _ checked _ _ Yes Writer Find) Body).
    + unfold invoke in Run. rewrite Find in Run. discriminate.
Qed.

Local Ltac straight k Safe Run :=
  match type of Run with
  | step _ _ ?cmd ?start = Ok (?flag,?last) =>
      exact (atomic k cmd start flag last Safe Run)
  end.

Lemma step_sound k : Sound k ->
  forall c s sig t, fits c = true ->
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
    top (heap s) <= top (heap t).
Proof.
  intros IH c. induction c as
    [|x e|a j e|a j e|c IHc d IHd|b c IHc d IHd|b c IHc|
     |es|xs f args|e|g e|a tier j e|dest di source si n|dest di source si n|
     x source j e classes|a tier j e]; intros s sig t Safe Run; unfold fits in Safe.
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
  - cbn [controlSafeb] in Safe. apply andb_true_iff in Safe as [A B].
    cbn [step] in Run. destruct (bind_ok Run) as [[flag mid] [First Rest]].
    pose proof (IHc s flag mid A First) as Bound. destruct flag.
    + exact (Z.le_trans _ _ _ Bound (IHd mid sig t B Rest)).
    + injection Rest as Signal Last. subst t. exact Bound.
    + injection Rest as Signal Last. subst t. exact Bound.
  - cbn [controlSafeb] in Safe. apply andb_true_iff in Safe as [A B].
    cbn [step] in Run. destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + exact (IHc s sig t A Branch).
    + exact (IHd s sig t B Branch).
  - cbn [controlSafeb] in Safe. cbn [step] in Run.
    destruct (bind_ok Run) as [test [_ Branch]]. destruct test.
    + destruct (bind_ok Branch) as [[flag mid] [Body Rest]].
      pose proof (IHc s flag mid Safe Body) as Bound. destruct flag.
      * exact (Z.le_trans _ _ _ Bound (IH (While b c) mid sig t Safe Rest)).
      * injection Rest as Signal Last. subst t. exact Bound.
      * injection Rest as Signal Last. subst t. exact Bound.
    + injection Branch as Signal Last. subst t. apply Z.le_refl.
  - straight k Safe Run.
  - straight k Safe Run.
  - cbn [step] in Run. destruct (bind_ok Run) as [vs [_ Rest]].
    destruct (bind_ok Rest) as [[ws mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    exact (call k f vs s ws mid IH Safe Call).
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
  - straight k Safe Run.
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; intros c s sig t Good Run.
  - discriminate.
  - rewrite exec_unroll in Run. exact (step_sound k IH c s sig t Good Run).
Qed.

Theorem monotone name k args m vs t :
  allowed name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> top m <= top t.
Proof.
  intros Safe Run. exact (call k name args _ _ _ (sound k) Safe (from_run _ _ _ _ _ _ Run)).
Qed.

Import AguaLPendingBlockPrepare.
Lemma middle_safe : fits (append_code middleCode Skip) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma middle_bound k s mid :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (append_code middleCode Skip) s = Ok (Normal,mid) ->
  top (heap s) <= top (heap mid).
Proof.
  exact (step_sound k (sound k) _ s Normal mid middle_safe).
Qed.

End AguaLPendingIwMonotone.
Print Assumptions AguaLPendingIwMonotone.checked AguaLPendingIwMonotone.monotone
  AguaLPendingIwMonotone.middle_bound.
