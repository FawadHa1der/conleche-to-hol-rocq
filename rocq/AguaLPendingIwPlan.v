(** A finite check over the generated call edges. Ordinary drivers do
    not store. A small set of allocation wrappers is checked at its
    actual arity and interpreted separately. The strict fuel bound allows
    replace_fvars to re-enter nest_hole_img_ds. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwCalls AguaLInlineBody.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwPlan.

Definition driver (name : string) := existsb (String.eqb name)
  (match String.length name with
   | 8%nat => ["nest_pos"]
   | 9%nat => ["fv_map_at";"nest_cont";"nest_root"]
   | 10%nat => ["class_read";"nest_arity";"nest_crest";"nest_ctors";"nest_frame";"nest_holes";
       "nest_seeds";"pi_binders"]
   | 11%nat => ["class_seeds";"nest_fields"]
   | 12%nat => ["class_key_of";"class_majors";"nest_ctor_nf";"nest_hole_at";"nest_pos_app";
       "nest_uniform";"param_levels";"struct_ps_at"]
   | 13%nat => ["block_caps_at";"block_raw_rec";"class_n_pc_of";"nest_cont_key";"nest_cont_new";
       "nest_ctors_u4";"nest_hole_img";"nest_holes_go";"nest_pos_bind";
       "nest_pos_fvar";"rec_target_of";"replace_fvars"]
   | 14%nat => ["block_caps_fin";"block_nest_ctx";"check_sum_ctor";"check_sum_tele";
       "install_header";"nest_container";"nest_ctors_one";"nest_frame_grp";
       "nest_inst_type";"whnf_telescope"]
   | 15%nat => ["check_sum_ctors";"class_read_slot";"cons_block_inds";"nest_ctor_entry";
       "nest_ctors_walk";"nest_grow_group";"nest_root_canon";"nest_uniform_cs";
       "nest_uniform_ok";"param_levels_go";"struct_ps_at_go";"target_ctors_of";
       "target_major_of"]
   | 16%nat => ["check_block_tele";"class_read_minor";"class_read_slots";"nest_canon_crest";
       "nest_ctors_crest";"nest_frame_holes";"nest_frame_mates";
       "nest_group_ctors";"replace_fvars_go"]
   | 17%nat => ["block_shape_large";"check_block_agree";"check_block_ctors";"check_block_teles";
       "class_read_finish";"nest_accept_group";"nest_ctors_res_ok";
       "nest_inst_type_ty";"struct_used_later"]
   | 18%nat => ["check_constant_val";"class_read_classes";"class_read_mot_pos";
       "class_read_rec_cls";"replace_fvars_node"]
   | 19%nat => ["block_shape_recs_of";"block_shape_rhss_of";"check_block_classes";
       "check_sum_ctor_tail";"check_sum_tele_slow";"nest_frame_mates_go";
       "nest_hole_img_frame";"target_canon_params";"target_outside_inst"]
   | 20%nat => ["check_abs_ctor_sorts";"check_block_ctors_go";"class_read_minor_ih1";
       "class_read_minor_ihs";"nest_cont_new_active";"nest_cont_new_finish";
       "struct_ctor_resid_ok"]
   | 21%nat => ["check_block_agree_one";"check_block_ctors_one";"class_read_minor_tail";
       "class_read_slots_next";"class_read_slots_snoc";"nest_ctor_entry_strip";
       "target_major_of_const"]
   | 22%nat => ["check_block_positivity";"class_read_slot_motive";"target_major_of_member"]
   | 23%nat => ["check_block_inds_cv_tas";"class_read_minor_finish";"target_major_of_outside"]
   | 24%nat => ["check_abs_ctor_sorts_all";"check_abs_ctor_sorts_one";
       "check_block_classes_keys"]
   | 26%nat => ["check_block_inds_cv_tas_go";"check_block_positivity_nfs"]
   | 28%nat => ["target_major_of_outside_tail"]
   | 33%nat => ["check_block_positivity_nfs_member"]
   | _ => [] end).

Definition writers := [
  ("iw_alloc",1%nat);("strip_pis",2%nat);("check_struct_field_sorts_i",10%nat);
   ("block_caps_ctor_names",2%nat);("block_shape_member_names",1%nat);
   ("block_shape_n_idxs",1%nat);("block_shape_nest_ctx",3%nat);
   ("check_block_positivity_init",0%nat);("sl_new1",1%nat);("get_app_args_f",2%nat);
   ("class_key_canon",3%nat);("nest_phs",1%nat);("nest_ctx_root_holes",1%nat);
   ("nest_hole_img_ds",3%nat);("nest_seed_of",8%nat);("nest_container_ctors",4%nat)].
Definition writer name n := existsb
  (fun e => String.eqb name (fst e) && Nat.eqb n (snd e)) writers.
Definition allowed name n := driver name || (writer name n || AguaLPendingIwCalls.allowed name n).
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

Definition Below fuel :=
  forall k, (k < fuel)%nat -> forall name args m vs t,
    allowed name (List.length args) = true ->
    run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
    Grows m t.

Lemma lower k : Below (Datatypes.S k) -> Below k.
Proof.
  intros Ready l Lt. exact (Ready l ltac:(lia)).
Qed.

Lemma small fuel k name args m vs t :
  Below fuel -> (k < fuel)%nat ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
  allowed name (List.length args) = true -> Grows m t.
Proof. intros Ready Lt Run Good. exact (Ready k Lt name args m vs t Good Run). Qed.

Lemma invoke_small k name args s vs t :
  Below (Datatypes.S k) -> allowed name (List.length args) = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (vs,t) -> Grows (heap s) (heap t).
Proof.
  intros Ready Safe Run. rewrite invoke_from_run in Run.
  destruct (run AguaCheckerSourceProgram k name args (heap s))
    as [[ws after]|err] eqn:Action; [|discriminate].
  injection Run as Result Last. subst t.
  exact (Ready k ltac:(lia) name args _ _ _ Safe Action).
Qed.

Lemma step_sound k :
  Below (Datatypes.S k) -> forall c s sig t, fits c = true ->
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
    exact (invoke_small k f vs s ws mid IH Safe Call).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.


Theorem ordinary k name args m vs t :
  Below k -> driver name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Driver Run.
  pose proof (from_run _ _ _ _ _ _ Run) as Inv.
  destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Lookup.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Inv) as (sig & last & Body & _ & Final).
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    destruct k as [|k]; [discriminate|]. rewrite exec_unroll in Body.
    exact (step_sound k Ready (body fd) (State m (localsInit args)) sig last
      (closed _ checked _ _ Driver Lookup) Body).
  - unfold invoke in Inv. rewrite Lookup in Inv. discriminate.
Qed.

End AguaLPendingIwPlan.
Print Assumptions AguaLPendingIwPlan.checked AguaLPendingIwPlan.step_sound
   AguaLPendingIwPlan.ordinary.
