(** The IW frontier is control cell 200. An allocation can consume its
    current tail but cannot change an earlier cell. Keep the bound and
    the observation together so the relation composes across calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLProtectedArray AguaLProtectedControlCell AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLProtectedArray AguaLProtectedControlCell AguaLFrontIdGet.
Module AguaLPendingIwPrefix.

Definition Preserved (limit : Z) m t :=
  limit <= top t /\ forall q, U q < limit -> cell t q = cell m q.
Definition Grows m t := Preserved (top m) m t.

Lemma refl m : Grows m m.
Proof. split; [apply Z.le_refl|intros; reflexivity]. Qed.

Lemma join limit m t u :
  Preserved limit m t -> Preserved limit t u -> Preserved limit m u.
Proof.
  intros [_ A] [Bound B]. split; [exact Bound|].
  intros q Old. rewrite B, A by exact Old. reflexivity.
Qed.

Lemma weaken limit m t : limit <= top m -> Grows m t -> Preserved limit m t.
Proof.
  intros Old [Bound Equal]. split; [lia|].
  intros q Small. apply Equal. lia.
Qed.

Lemma chain m t u : Grows m t -> Grows t u -> Grows m u.
Proof.
  intros A B. exact (join _ _ _ _ A (weaken _ _ _ (proj1 A) B)).
Qed.

Lemma reads m t q a b :
  Grows m t -> U q < top m ->
  ld64 m (tier0 200) q = Ok a -> ld64 t (tier0 200) q = Ok b -> b = a.
Proof.
  intros [_ Same] Old First Last.
  rewrite <- (front_id_ld64 _ _ _ _ Last), <- (front_id_ld64 _ _ _ _ First).
  exact (Same q Old).
Qed.

(** The exclusion list is checked against every body and call edge, for
    both workspace writes and writes to its allocation cursor. *)
Definition quiet name := negb (existsb (String.eqb name)
  (match String.length name with
   | 4%nat => ["rec2";"rec3";"rec4";"rec5";"rec6"]
   | 5%nat => ["check";"stmt1"]
   | 6%nat => ["cv_lps";"eq_at1"]
   | 7%nat => ["cert_eq";"check_a";"check_b";"er_copy";"iw_copy";
       "sl_cons";"sl_new1";"sl_snoc";"view_ls"]
   | 8%nat => ["cert_ctx";"cert_gcd";"cert_lor";"cert_xor";"er_to_iw";
       "iw_alloc";"iw_reset";"nest_phs";"nest_pos"]
   | 9%nat => ["canon_ctx";"cert_land";"fv_map_at";"hoist_app";"hoist_lam";
       "hoist_let";"nat_eq_be";"nat_eq_bl";"nat_eq_mu";"nat_eq_po";
       "nat_eq_pr";"nat_eq_un";"nest_cont";"nest_root";"pool_copy";
       "prep_copy";"prep_rest";"rci_block";"sl_append";"spn_to_iw";
       "strip_pis";"sum_rules"]
   | 10%nat => ["and_pin_ok";"cert_guard";"check_decl";"class_fe_r";"class_read";
       "erase_each";"hoist_deps";"hoist_emit";"hoist_fvar";"hoist_note";
       "hoist_proj";"hoist_walk";"hoist_zero";"nat_eq_ctx";"nest_arity";
       "nest_crest";"nest_ctors";"nest_frame";"nest_holes";"nest_seeds";
       "pi_binders";"prep_front";"strip_lams";"target_k53"]
   | 11%nat => ["block_parts";"block_shape";"block_split";"canon_names";"check_block";
       "ci_canon_eq";"class_seeds";"classes_nfs";"ctor_member";"cv_canon_eq";
       "hoist_apply";"hoist_chain";"n_idxs_copy";"nat_eq_disp";"nat_op_deps";
       "nat_op_pins";"nest_fields";"nest_phs_go";"rom_and_pin"]
   | 12%nat => ["block_counts";"block_groups";"cert_div_mod";"cert_two_eqs";"ci_canon_rec";
       "class_key_of";"class_majors";"fvar_type_ds";"hoist_bucket";"hoist_forall";
       "install_step";"nat_eq_list2";"nat_eq_list3";"nat_eq_list4";"nat_op_guard";
       "nat_op_names";"nest_ctor_nf";"nest_hole_at";"nest_pos_app";"nest_seed_of";
       "nest_uniform";"param_levels";"quot_pin_hit";"rci_block_to";"rom_pin_sets";
       "struct_ps_at";"sum_rules_go";"target_holes"]
   | 13%nat => ["aux_rule_fire";"basis_pin_hit";"block_caps_at";"block_raw_rec";"block_rec_got";
       "canon_eq_list";"canon_expr_eq";"cert_ctx_main";"cert_ctx_pins";"check_pending";
       "check_thm_val";"ci_canon_defn";"class_ctor_of";"class_fe_r_go";"class_n_pc_of";
       "class_rule_ok";"classes_ctors";"defn_div_gate";"defn_nat_cert";"defn_nat_gate";
       "gen_rec_check";"hoist_closure";"hoist_deps_of";"install_value";"nat_op_pins_a";
       "nat_op_pins_b";"nat_op_pins_c";"nat_op_record";"nest_cont_key";"nest_cont_new";
       "nest_ctors_u4";"nest_hole_img";"nest_holes_go";"nest_pos_bind";"nest_pos_fvar";
       "prep_copy_rec";"rec_target_of";"replace_fvars"]
   | 14%nat => ["block_caps_fin";"block_nest_ctx";"block_rec_want";"canon_names_go";"canon_rules_eq";
       "check_decl_thm";"check_defn_val";"check_ind_decl";"check_sum_ctor";"check_sum_tele";
       "class_const_ok";"class_ctors_of";"class_gen_rule";"class_rules_ok";"erase_fvar_tys";
       "get_app_args_f";"hoist_block_go";"hoist_close_go";"hoist_rules_go";"install_header";
       "nest_container";"nest_ctors_one";"nest_frame_grp";"nest_inst_type";"ptr_list_names";
       "ptr_names_copy";"struct_proj_ps";"target_ctor_at";"whnf_telescope"]
   | 15%nat => ["block_groups_go";"block_shape_fin";"block_shape_lps";"canon_levels_eq";"cert_shift_left";
       "check_block_rec";"check_decl_defn";"check_decl_quot";"check_shapeless";"check_sum_ctors";
       "class_fields_of";"class_former_ty";"class_gen_major";"class_key_canon";"class_read_slot";
       "class_rec_ty_ok";"cons_block_inds";"install_fold_go";"install_step_go";"mk_target_major";
       "nest_ctor_entry";"nest_ctors_walk";"nest_grow_group";"nest_root_canon";"nest_seed_of_go";
       "nest_uniform_cs";"nest_uniform_ok";"param_levels_go";"prepare_prelude";"rom_basis_decls";
       "struct_ps_at_go";"target_ctors_of";"target_k53_args";"target_k53_tele";"target_major_at";
       "target_major_of";"target_rec_pins"]
   | 16%nat => ["block_groups_one";"block_rec_lps_ok";"block_shape_pack";"block_shape_seal";"block_shape_tail";
       "block_split_recs";"cert_div_mod_eqs";"cert_shift_right";"check_basis_decl";"check_block_inds";
       "check_block_pass";"check_block_tail";"check_block_tele";"check_decl_axiom";"check_opaque_val";
       "check_pending_go";"class_gen_rec_ty";"class_read_minor";"class_read_slots";"class_rec_tys_ok";
       "hoist_targets_go";"nat_op_equations";"nest_canon_crest";"nest_ctors_crest";"nest_frame_holes";
       "nest_frame_mates";"nest_group_ctors";"nest_hole_img_ds";"replace_fvars_go";"target_k53_heads";
       "target_major_nfs";"tgt_stored_rules"]
   | 17%nat => ["block_counts_head";"block_rec_lps_one";"block_shape_build";"block_shape_large";"block_split_ctors";
       "check_block_agree";"check_block_ctors";"check_block_teles";"check_decl_opaque";"check_div_mod_pin";
       "check_value_group";"class_ctor_of_nfs";"class_nodes_agree";"class_read_finish";"class_stream_recs";
       "div_mod_env_guard";"install_decl_step";"install_fold_next";"member_names_copy";"nat_div_mod_names";
       "nest_accept_group";"nest_ctors_res_ok";"nest_inst_type_ty";"rom_basis_decls_a";"struct_used_later";
       "subst_const0_list"]
   | 18%nat => ["block_shape_n_idxs";"check_block_tables";"check_constant_val";"check_pending_next";"class_fields_agree";
       "class_fields_of_go";"class_gen_ih_parts";"class_gen_minor_ty";"class_key_canon_go";"class_read_classes";
       "class_read_mot_pos";"class_read_rec_cls";"class_rules_ok_one";"cons_block_recs_tf";"div_mod_cert_guard";
       "div_mod_cert_stmts";"gen_rec_check_prep";"replace_fvars_node";"struct_proj_bodies";"struct_proj_guards";
       "subst_const0_pairs";"target_class_match"]
   | 19%nat => ["block_member_counts";"block_rec_lps_ok_go";"block_shape_pins_ok";"block_shape_recs_of";"block_shape_rhss_of";
       "cert_div_mod_guards";"check_block_classes";"check_div_mod_certs";"check_sum_ctor_tail";"check_sum_tele_slow";
       "class_gen_motive_ty";"class_gen_rule_body";"class_recs_rules_ok";"div_mod_cert_proofs";"div_mod_certs_guard";
       "hoist_nat_op_ground";"nest_ctx_root_holes";"nest_frame_mates_go";"nest_hole_img_ds_go";"nest_hole_img_frame";
       "open_pis_at_fvars_f";"target_canon_params";"target_outside_inst";"target_pi_doms_with"]
   | 20%nat => ["abstract_prefix_list";"block_shape_ctors_of";"block_shape_names_of";"block_shape_nest_ctx";"check_abs_ctor_sorts";
       "check_block_ctors_go";"check_block_pass_rec";"check_block_tail_rec";"check_div_mod_pin_at";"class_gen_major_open";
       "class_gen_major_tail";"class_gen_rule_call1";"class_gen_rule_close";"class_read_minor_ih1";"class_read_minor_ihs";
       "class_rule_ok_guards";"install_value_guards";"nest_cont_new_active";"nest_cont_new_finish";"nest_container_ctors";
       "struct_ctor_resid_ok";"struct_used_later_go";"target_major_default";"target_params_def_eq"]
   | 21%nat => ["block_caps_ctor_names";"block_rec_name_set_ok";"block_shape_all_ctors";"block_shape_with_sort";"check_block_agree_one";
       "check_block_ctors_one";"check_block_idx_sorts";"class_const_ok_header";"class_gen_rec_ty_tail";"class_read_minor_tail";
       "class_read_slots_next";"class_read_slots_snoc";"div_mod_cert_stmts_at";"nest_ctor_entry_strip";"struct_proj_bodies_go";
       "target_major_of_const";"target_rec_pins_names";"target_rec_pins_split"]
   | 22%nat => ["block_member_counts_go";"block_shape_ctors_copy";"block_shape_members_of";"block_shape_pins_ctors";"check_block_positivity";
       "check_block_tables_one";"check_div_mod_pin_loop";"class_gen_minor_ty_ih1";"class_read_slot_motive";"class_rec_ty_ok_guards";
       "class_recs_rules_ok_go";"div_mod_certs_guard_go";"nest_ctx_root_holes_go";"struct_proj_guards_row";"struct_used_later_list";
       "target_major_of_member";"tgt_stored_rules_remap"]
   | 23%nat => ["block_rec_split_own_aux";"block_shape_result_sort";"check_block_inds_cv_tas";"check_div_mod_pin_value";"check_shapeless_formers";
       "check_struct_proj_table";"class_gen_minor_ty_body";"class_gen_rule_calls_go";"class_gen_rule_pvars_go";"class_read_minor_finish";
       "nest_container_ctors_go";"target_major_of_outside"]
   | 24%nat => ["block_member_counts_find";"block_rec_want_aux_names";"block_shape_all_ctors_go";"block_shape_member_names";"block_shape_pins_formers";
       "check_abs_ctor_sorts_all";"check_abs_ctor_sorts_one";"check_block_classes_keys";"class_gen_minor_ty_close";"class_gen_minor_ty_concl";
       "class_gen_prefix_binders";"gen_rec_check_former_tys"]
   | 25%nat => ["check_block_idx_sorts_one";"class_gen_minor_ty_concl2";"class_gen_minor_ty_ihs_go";"class_gen_rule_call1_tail";"target_params_def_eq_step"]
   | 26%nat => ["check_block_inds_cv_tas_go";"check_block_positivity_nfs";"check_struct_field_sorts_i";"class_gen_rule_call1_close";"gen_rec_check_former_tys_c"]
   | 27%nat => ["check_block_positivity_init";"class_gen_minor_ty_ih1_tail"]
   | 28%nat => ["class_gen_minor_ty_ih1_close";"target_major_of_outside_tail"]
   | 29%nat => ["check_struct_field_sorts_i_go"]
   | 33%nat => ["check_block_positivity_nfs_member";"class_gen_prefix_binders_slots_go"]
   | 35%nat => ["class_gen_prefix_binders_slot_minor"]
   | 36%nat => ["class_gen_prefix_binders_slot_motive"]
   | _ => [] end)).

Lemma untouched :
  arrayProgramSafeb 200 quiet AguaCheckerSourceProgram = true /\
  controlProgramSafeb (W 200) quiet AguaCheckerSourceProgram = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke W U set64 add.
Lemma quiet_call name k args s ws t :
  quiet name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (ws,t) -> Grows (heap s) (heap t).
Proof.
  intros Safe Run. split.
  - pose proof (call_control_preserved (W 200) quiet AguaCheckerSourceProgram k
      name args s ws t (control_program_closed _ _ _ (proj2 untouched)) Safe Run) as Ctl.
    unfold ControlPreserved in Ctl. unfold top. rewrite Ctl. apply Z.le_refl.
  - pose proof (call_array_preserved 200 quiet AguaCheckerSourceProgram k
      name args s ws t (array_program_closed _ _ _ (proj1 untouched)) Safe Run
      (tier0 200) eq_refl) as Array.
    intros q _. unfold cell,readWord. rewrite Array. reflexivity.
Qed.

Lemma quiet_run name k args m ws t :
  quiet name = true ->
  run AguaCheckerSourceProgram k name args m = Ok (ws,t) -> Grows m t.
Proof.
  intros Safe Run.
  exact (quiet_call _ _ _ _ _ _ Safe (from_run _ _ _ _ _ _ Run)).
Qed.

Lemma allocated k n m ptr t :
  run AguaCheckerSourceProgram k "iw_alloc" [n] m = Ok (ptr,t) ->
  Grows m t /\ U (hd (W 0) ptr) = top m /\ top m + U n < wordModulus /\
  top t = top m + U n.
Proof.
  intro Run. destruct (alloc _ _ _ _ _ Run) as (Base & Room & Bump & Kept).
  split; [|exact (conj Base (conj Room Bump))]. split.
  - pose proof (U_range n). lia.
  - intros q _. apply Kept.
Qed.

Lemma store limit m p v :
  limit <= top m -> limit <= U p ->
  Preserved limit m (set64 m (tier0 200) p v).
Proof.
  intros Bound Fresh. split; [rewrite write_top; exact Bound|].
  intros q Old. unfold cell. apply read_word_set64_index. intro E. subst q. lia.
Qed.

Lemma spn_top m v : Grows m (set64 m (tier0 1) (W 136) v).
Proof.
  split.
  - unfold top. rewrite read_word_set64_index; [apply Z.le_refl|].
    intro E. apply (f_equal U) in E. rewrite !U_W in E. discriminate.
  - intros q _. unfold cell. apply read_word_set64_other. discriminate.
Qed.

End AguaLPendingIwPrefix.
Print Assumptions AguaLPendingIwPrefix.untouched AguaLPendingIwPrefix.quiet_call
  AguaLPendingIwPrefix.allocated AguaLPendingIwPrefix.reads.
