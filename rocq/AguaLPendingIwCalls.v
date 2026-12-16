(** Successful recursive traversals may allocate records, vectors, and
    lists. Check every edge to these writers at its actual call arity.
    Driver bodies themselves have no stores or loops. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites AguaLPendingIwVectors AguaLInlineBody.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwCalls.

Definition driver name := existsb (String.eqb name)
  ["block_rec_lps_ok";"block_rec_lps_ok_go";"block_rec_lps_one";"block_shape_lps";
   "block_rec_got";"block_rec_name_set_ok";"block_rec_split_own_aux";"block_rec_want";
   "block_split";"block_split_ctors";"block_split_recs";
   "class_const_ok";"class_const_ok_header";"class_fe_r";"class_fe_r_go";
   "class_gen_major";"class_gen_major_open";"class_gen_major_tail";
   "class_gen_rec_ty";"class_gen_rec_ty_tail";"class_rec_ty_ok";"class_rec_ty_ok_guards";
   "class_rec_tys_ok";"cv_lps";"target_major_at";"target_major_default"].
Definition record name := existsb (String.eqb name)
  ["rec2";"rec3";"rec4";"rec5";"rec6";"block_shape_pack";"mk_target_major";"check_block_pass_rec"].
Definition writer name n :=
  record name ||
  ((String.eqb name "er_to_iw" && Nat.eqb n 2) ||
  ((String.eqb name "fvar_type_ds" && Nat.eqb n 2) ||
  ((String.eqb name "open_pis_at_fvars_f" && Nat.eqb n 3) ||
  ((String.eqb name "sl_append" && Nat.eqb n 4) ||
  ((String.eqb name "sl_cons" && Nat.eqb n 3) ||
   (String.eqb name "sl_snoc" && Nat.eqb n 3)))))).
Definition allowed name n := driver name || (writer name n || quiet name).
Fixpoint fits c :=
  match c with
  | Skip | Assign _ _ | Return _ | Stop _ => true
  | Seq x y | Ite _ x y => fits x && fits y
  | Call _ name args => allowed name (List.length args)
  | _ => false
  end.
Definition check (p : program) :=
  forallb (fun e => negb (driver (fst e)) || fits (body (snd e))) p.
Lemma checked : check AguaCheckerSourceProgram = true.
Proof. vm_compute. reflexivity. Qed.

Lemma closed p :
  check p = true -> forall name fd, driver name = true ->
  lookup p name = Some fd -> fits (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program name fd Yes Find; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name key) eqn:Same.
  - apply String.eqb_eq in Same. subst name. injection Find as Eq. subst fd.
    rewrite Yes in Head. exact Head.
  - exact (IH Tail name fd Yes Find).
Qed.

Local Opaque AguaCheckerSourceProgram W U add sub mul.
Lemma records name k args m vs t :
  record name = true -> run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
  Grows m t.
Proof.
  intros Which Run. unfold record in Which.
  apply existsb_exists in Which as (f & Member & Same).
  apply String.eqb_eq in Same. subst f.
  destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst name.
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 2 k args m vs t
      AguaLPendingIwWrites.record2 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 3 k args m vs t
      AguaLPendingIwWrites.record3 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 4 k args m vs t
      AguaLPendingIwWrites.record4 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 5 k args m vs t
      AguaLPendingIwWrites.record5 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 6 k args m vs t
      AguaLPendingIwWrites.record6 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 9 k args m vs t
      AguaLPendingIwWrites.record9 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 13 k args m vs t
      AguaLPendingIwWrites.record13 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
  - exact (proj1 (AguaLPendingIwWrites.record_frame _ 19 k args m vs t
      AguaLPendingIwWrites.record19 ltac:(lia) ltac:(unfold wordModulus; lia) Run)).
Qed.

Lemma leaf k name args m values t :
  writer name (List.length args) = true ->
  run AguaCheckerSourceProgram k name args m = Ok (values,t) -> Grows m t.
Proof.
  intros Good Run. unfold writer in Good.
  apply orb_true_iff in Good as [Rec|Rest].
  { exact (records _ _ _ _ _ _ Rec Run). }
  apply orb_true_iff in Rest as [Er|Rest].
  { apply andb_true_iff in Er as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|x [|n [|extra tail]]]; try discriminate Len.
    exact (AguaLPendingIwWrites.from_er _ _ _ _ _ _ Run). }
  apply orb_true_iff in Rest as [Vector|Rest].
  { apply andb_true_iff in Vector as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|x [|n [|extra tail]]]; try discriminate Len.
    exact (AguaLPendingIwVectors.vector _ _ _ _ _ _ Run). }
  apply orb_true_iff in Rest as [Opens|Rest].
  { apply andb_true_iff in Opens as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|n [|e [|b [|extra tail]]]]; try discriminate Len.
    exact (AguaLPendingIwVectors.opened _ _ _ _ _ _ _ Run). }
  apply orb_true_iff in Rest as [Append|Rest].
  { apply andb_true_iff in Append as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|x [|nx [|y [|ny [|extra tail]]]]]; try discriminate Len.
    exact (AguaLPendingIwWrites.append _ _ _ _ _ _ _ _ Run). }
  apply orb_true_iff in Rest as [Cons|Snoc].
  - apply andb_true_iff in Cons as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|x [|xs [|n [|extra tail]]]]; try discriminate Len.
    exact (AguaLPendingIwWrites.cons _ _ _ _ _ _ _ Run).
  - apply andb_true_iff in Snoc as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|xs [|n [|x [|extra tail]]]]; try discriminate Len.
    exact (AguaLPendingIwWrites.snoc _ _ _ _ _ _ _ Run).
Qed.

Definition Sound k :=
  forall c s sig t, fits c = true ->
    exec AguaCheckerSourceProgram k c s = Ok (sig,t) -> Grows (heap s) (heap t).

Lemma call k name args s values t :
  Sound k -> allowed name (List.length args) = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) -> Grows (heap s) (heap t).
Proof.
  intros IH Good Run. unfold allowed in Good. apply orb_true_iff in Good as [Driver|Rest].
  - destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Lookup.
    + destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run) as (sig & last & Body & _ & Final).
      subst t. exact (IH (body fd) (State (heap s) (localsInit args)) sig last
        (closed _ checked _ _ Driver Lookup) Body).
    + unfold invoke in Run. rewrite Lookup in Run. discriminate.
  - apply orb_true_iff in Rest as [Writer|Quiet].
    + rewrite invoke_from_run in Run.
      destruct (run AguaCheckerSourceProgram k name args (heap s))
        as [[ws after]|err] eqn:Action; [|discriminate].
      injection Run as Result Last. subst t. exact (leaf k name args _ _ _ Writer Action).
    + exact (quiet_call _ _ _ _ _ _ Quiet Run).
Qed.

Lemma step_sound k :
  Sound k -> forall c s sig t, fits c = true ->
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
    Grows (heap s) (heap t).
Proof.
  intros IH c.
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
  - destruct (bind_ok Run) as [vs [_ Result]].
    injection Result as Signal Last. subst t. apply refl.
  - destruct (bind_ok Run) as [vs [Args Rest]].
    destruct (bind_ok Rest) as [[ws mid] [Call Result]].
    injection Result as Signal Last. subst t. rewrite setLocs_heap.
    rewrite <- (@AguaLInlineBody.eval_args_length args s vs Args) in Safe.
    exact (call k f vs s ws mid IH Safe Call).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.

Theorem sound k : Sound k.
Proof.
  induction k as [|k IH]; intros c s sig t Good Run.
  - discriminate.
  - rewrite exec_unroll in Run. exact (step_sound k IH c s sig t Good Run).
Qed.

Theorem run_grows name k args m vs t :
  allowed name (List.length args) = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  intros Safe Run.
  exact (call k name args _ _ _ (sound k) Safe (from_run _ _ _ _ _ _ Run)).
Qed.

End AguaLPendingIwCalls.
Print Assumptions AguaLPendingIwCalls.checked AguaLPendingIwCalls.sound
  AguaLPendingIwCalls.step_sound AguaLPendingIwCalls.run_grows.
