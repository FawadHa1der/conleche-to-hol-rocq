(** check_a enters scratch before the only edge from installation
    into install_step_go. Track that flag through partial executions,
    including every intervening call, branch and loop. Both cuts below
    are checked against the pinned program by reduction. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceCursor AguaLPendingGraphBoundary
  AguaCheckerSourceProgram AguaCheckerSourcePart025.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceCursor.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceScratch.
Local Notation P := AguaCheckerSourceProgram.
(** Exclude routines which can reset the flag or temporarily mask it. *)
Definition unchanged name := negb (existsb (String.eqb name)
  ["caps_parts";"check";"check_a";"check_b";
   "check_pending";"check_pending_go";"check_pending_next";"install_decl_step";
   "install_fold_go";"install_fold_next";"install_step";"is_none";
   "is_some";"pci_ctor";"pci_defn";"pci_ind";
   "pci_plain";"pci_rec";"pe_app";"pe_arm";
   "pe_at";"pe_const";"pe_forall";"pe_lam";
   "pe_let";"pe_lit";"pe_proj";"pi_app";
   "pi_bvar";"pi_const";"pi_forall";"pi_fvar";
   "pi_imax";"pi_lam";"pi_let";"pi_lit";
   "pi_lit_str";"pi_ls";"pi_max";"pi_nanon";
   "pi_nnum";"pi_nstr";"pi_param";"pi_proj";
   "pi_sort";"pi_succ";"pi_zero";"pl_arm";
   "pl_at";"pls_arm";"pn_arm";"pn_at";
   "proj_a";"proj_b";"promote_caps";"promote_ci";
   "promote_ci_list";"promote_cv";"promote_e";"promote_e_list";
   "promote_fire";"promote_l";"promote_l_list";"promote_l_pool";
   "promote_ls";"promote_n";"promote_n_list";"promote_new";
   "promote_new_consts";"promote_new_tables";"promote_proj_table";"promote_proj_tables";
   "promote_rule";"promote_rules";"promote_slice";"promote_vg";
   "ps_at";"scratch_drop";"scratch_enter";"scratch_reset"]).

(** Functions outside the backward cone of the selected arithmetic
    writers and wrappers. Stop the search at install_step_go. *)
Definition outside name := negb (existsb (String.eqb name)
  ["block_nest_ctx";"block_parts";"block_rec_name_set_ok";"block_rec_want";
   "block_rec_want_aux_names";"block_shape";"block_shape_build";"block_shape_fin";
   "block_shape_nest_ctx";"block_shape_tail";"bool_true_shortcut";"cert_div_mod";
   "cert_div_mod_eqs";"cert_div_mod_guards";"cert_eq";"cert_gcd";
   "cert_guard";"cert_land";"cert_lor";"cert_shift_left";
   "cert_shift_right";"cert_two_eqs";"cert_xor";"certify_nat_eqs";
   "check";"check_abs_ctor_sorts";"check_abs_ctor_sorts_all";"check_abs_ctor_sorts_one";
   "check_b";"check_block";"check_block_agree";"check_block_agree_one";
   "check_block_classes";"check_block_ctors";"check_block_ctors_go";"check_block_ctors_one";
   "check_block_doms_at";"check_block_idx_sorts";"check_block_idx_sorts_one";"check_block_inds";
   "check_block_pass";"check_block_positivity";"check_block_rec";"check_block_tail";
   "check_block_tail_rec";"check_block_tele";"check_block_teles";"check_constant_val";
   "check_decl";"check_decl_axiom";"check_decl_defn";"check_decl_opaque";
   "check_decl_thm";"check_defn_val";"check_div_mod_certs";"check_div_mod_pin";
   "check_div_mod_pin_at";"check_div_mod_pin_loop";"check_div_mod_pin_value";"check_ind_decl";
   "check_opaque_val";"check_pending";"check_pending_go";"check_pending_next";
   "check_reduce_pin";"check_shapeless";"check_shapeless_formers";"check_struct_doms_at";
   "check_struct_field_sorts_i";"check_struct_field_sorts_i_go";"check_sum_ctor";"check_sum_ctor_tail";
   "check_sum_ctors";"check_sum_tele";"check_sum_tele_slow";"check_thm_val";
   "check_type_pins";"check_value_group";"class_const_ok";"class_const_ok_header";
   "class_ctor_of";"class_ctors_of";"class_fields_agree";"class_former_ty";
   "class_majors";"class_nodes_agree";"class_rec_ty_ok";"class_rec_tys_ok";
   "class_recs_rules_ok";"class_recs_rules_ok_go";"class_rule_ok";"class_rule_ok_guards";
   "class_rules_ok";"class_rules_ok_one";"class_stream_recs";"classes_ctors";
   "classes_nfs";"const_ty_at";"const_val_at";"defeq";
   "defeq_arg";"defeq_binders";"defeq_body";"defeq_e";
   "defeq_lams";"defeq_lams_inner";"defeq_list";"defeq_list_rev";
   "defeq_lst";"defeq_offset";"defeq_peel";"defeq_proj_pair";
   "defeq_spine";"defeq_spine2";"defeq_stuck";"defeq_tail";
   "defn_div_gate";"defn_nat_cert";"defn_nat_gate";"delta_quick";
   "div_mod_cert_stmts";"div_mod_cert_stmts_at";"div_mod_certs_guard";"ensure_sort";
   "ensure_sort_core";"eq_at1";"eta_cert";"eta_cert_body";
   "eta_cert_ty";"gcd_step";"gen_rec_check";"gen_rec_check_former_tys_c";
   "gen_rec_check_prep";"infer";"infer_app";"infer_app_io";
   "infer_body";"infer_body_io";"infer_const";"infer_forall";
   "infer_forall_io";"infer_io";"infer_lam";"infer_lam_io";
   "infer_lams";"infer_lams_leaf";"infer_let";"infer_lit";
   "infer_pis";"infer_pis_leaf";"infer_proj";"infer_proj_at";
   "infer_spine";"infer_spine_arg";"infer_spine_io";"infer_type_core";
   "inst_lp";"inst_lp_core";"inst_lp_fast";"inst_spine_pins";
   "install_header";"install_step_go";"install_value";"install_value_guards";
   "intern_ls_iw";"iota_certs_full";"iota_certs_full_aux";"iota_certs_full_check";
   "iota_certs_full_flush";"iota_certs_full_forall";"iota_index_ok";"iota_rec_at";
   "iota_rec_c";"iota_rec_cmp";"iota_rec_fam";"iota_rec_fire";
   "iota_rec_fire2";"iota_rec_major";"iota_rec_vck";"is_def_eq_core";
   "lams_open";"lazy_delta_proj_reduction";"lazy_delta_reduction";"lazy_delta_step";
   "lazy_iter";"lazy_nat";"ldpr_exit";"lds_both";
   "lds_left";"lds_right";"lds_same";"lds_unfold2";
   "list_cons_ty_ok";"list_nil_ty_ok";"lit_major_to_ctor";"lit_to_ctor_if_nat";
   "lp_app";"lp_forall";"lp_fvar";"lp_go";
   "lp_lam";"lp_let";"lp_let_tail";"lp_proj";
   "m2c_and";"m2c_and2";"m2c_arms";"m2c_check";
   "m2c_ctor";"m2c_eta";"m2c_head";"m2c_k";
   "m2c_k2";"m2c_pre";"major_to_ctor";"name_rec";
   "name_rec_i";"nat_add";"nat_add_lit";"nat_div_lit";
   "nat_divmod";"nat_gcd";"nat_gcd_lit";"nat_land";
   "nat_land_lit";"nat_lit_to_ctor";"nat_lor";"nat_lor_lit";
   "nat_mod_lit";"nat_mul";"nat_mul_lit";"nat_op_result";
   "nat_pow";"nat_pow_lit";"nat_pred";"nat_pred_lit";
   "nat_shl";"nat_shl_lit";"nat_shr";"nat_shr_lit";
   "nat_sub";"nat_sub_lit";"nat_succ_lit";"nat_xor";
   "nat_xor_lit";"nest_cont";"nest_cont_key";"nest_cont_new";
   "nest_ctors";"nest_ctors_crest";"nest_ctors_one";"nest_ctors_walk";
   "nest_fields";"nest_frame";"nest_grow_group";"nest_inst_type";
   "nest_inst_type_ty";"nest_pos";"nest_pos_app";"nest_pos_bind";
   "nest_root";"nest_root_canon";"nest_seeds";"nest_uniform";
   "nest_uniform_cs";"nest_uniform_ok";"param_levels";"peel_dom";
   "peel_leaf";"peel_step";"peel_step2";"pool_room";
   "prepare_major";"proj_lit_to_ctor";"proj_type_at";"proof_irrel";
   "proof_irrel_half";"prop_irrel";"quick_defeq";"quick_forall";
   "quick_lam";"rec_fire_args";"rec_fire_levels";"reduce_nat";
   "reduce_nat_ap";"reduce_nat_head";"reduce_nat_k";"reduce_nat_op";
   "reduce_nat_succ";"reduce_nat_wf";"reduce_proj_core";"rule_rhs_at";
   "sls_memo";"spine_cmp";"spn_ls";"str_ctor_pre";
   "str_lit_ctor";"str_lit_supported";"str_ls1";"str_sup_1";
   "str_sup_2";"str_sup_3";"str_sup_4";"str_sup_5";
   "string_of_list_ty_ok";"struct_ctor_resid_ok";"struct_eta_cert";"struct_eta_cert_go";
   "struct_eta_cert_tail";"struct_eta_cert_with";"struct_eta_cert_wtb";"struct_unit_cert";
   "struct_unit_head";"struct_unit_tail";"stuck_app";"stuck_app_cong";
   "stuck_irrel";"stuck_rest";"stuck_str";"target_class_match";
   "target_ctor_at";"target_k53";"target_k53_args";"target_k53_heads";
   "target_major_nfs";"target_major_of";"target_major_of_const";"target_major_of_member";
   "target_major_of_outside";"target_major_of_outside_tail";"target_major_pins";"target_outside_inst";
   "target_params_def_eq";"target_params_def_eq_step";"target_pin_tys";"target_rec_pins";
   "target_rec_pins_names";"try_unfold_proj_app";"unfold_definition";"unfold_defn_at";
   "unresolved_consts_error";"whnf";"whnf_app";"whnf_core";
   "whnf_core_app";"whnf_core_app2";"whnf_core_loop";"whnf_core_step";
   "whnf_core_step_proj";"whnf_loop";"whnf_step";"whnf_telescope";
   "whnf_top"]).

Fixpoint independent c :=
  match c with
  | Seq a b | Ite _ a b => independent a && independent b
  | While _ a => independent a
  | Call _ f _ => outside f
  | _ => true
  end.
Definition checked (p : program) := forallb (fun d =>
  negb (outside (fst d)) || String.eqb (fst d) "install_step" ||
  independent (body (snd d))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed : ControlClosed (W 1) unchanged P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma setup : lookup P "install_step" = Some AguaCheckerSourceFn0804.
Proof. reflexivity. Qed.
Lemma root : outside "check_a" = true.
Proof. vm_compute. reflexivity. Qed.
Lemma jump : unchanged "install_step_go" = true.
Proof. vm_compute. reflexivity. Qed.
Lemma setup_calls :
  outside "tbl_cnt" = true /\ outside "flush_caches" = true /\
  outside "scratch_enter" = true /\ outside "is_none" = true /\ outside "is_some" = true.
Proof. vm_compute. repeat split. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke outside unchanged.
Lemma found p : checked p = true -> forall f fd,
  lookup p f = Some fd -> outside f = true -> String.eqb f "install_step" = false ->
  independent (body fd) = true.
Proof.
  induction p as [|[name code] rest IH]; intros Check f fd Find Above Other; [discriminate|].
  cbn [checked forallb fst snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb f name) eqn:Eqn.
  - apply String.eqb_eq in Eqn. subst name. injection Find as Eq. subst fd.
    rewrite Above,Other in Head. exact Head.
  - exact (IH Tail _ _ Find Above Other).
Qed.

(** At the unique call entering the checked region, CTL[1] has already
    been initialized. The setup wrapper itself need not preserve it. *)
Definition Entered f s := unchanged f = true /\ Flag (heap s) = W 1.
Fixpoint Route k c s {struct c} : Prop :=
  match c with
  | Seq a b => Route k a s /\ forall mid,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,mid) -> Route k b mid
  | Ite _ a b => Route k a s /\ Route k b s
  | While _ a => independent a = true
  | Call _ f _ => outside f = true \/ Entered f s
  | _ => True
  end.
Lemma unrelated k c s : independent c = true -> Route k c s.
Proof.
  revert s. induction c as [|x e|a i e|a i e|a IHa b IHb|cond a IHa b IHb|cond a IH|
    |es|ys f args|e|g e|a t i e|d i src r n|d i src r n|x src i e classes|a t i e];
    intros s Good; cbn [independent] in Good; cbn [Route]; try exact I.
  - apply andb_true_iff in Good as [A B]. split; [exact (IHa s A)|].
    intros t _. exact (IHb t B).
  - apply andb_true_iff in Good as [A B]. exact (conj (IHa s A) (IHb s B)).
  - exact Good.
  - left. exact Good.
Qed.
Lemma opening k s t :
  step P (exec P k) (Call [6%nat] "scratch_enter" []) s = Ok (Normal,t) ->
  Flag (heap t) = W 1.
Proof.
  intro Run. cbn [step evalArgs bind] in Run.
  destruct (invoke P (exec P k) "scratch_enter" [] s) as [[vs mid]|err] eqn:CallAt;
    cbn [bind] in Run; [|discriminate].
  injection Run as End. subst t. change (Flag (heap mid) = W 1).
  exact (proj1 (AguaLPendingGraphBoundary.enter _ _ _ _ CallAt)).
Qed.
Lemma entry f fd k s :
  lookup P f = Some fd -> outside f = true -> Route k (body fd) s.
Proof.
  intros Find Above. destruct (String.eqb f "install_step") eqn:Special.
  - apply String.eqb_eq in Special. subst f. rewrite setup in Find. injection Find as Eq. subst fd.
    destruct setup_calls as (Count & Flush & Enter & NoneCall & SomeCall).
    cbn [body AguaCheckerSourceFn0804].
    split; [left;exact Count|]. intros counted _.
    split; [left;exact Flush|]. intros flushed _.
    split; [left;exact Enter|]. intros opened Scratch.
    split; [right;exact (conj jump (opening _ _ _ Scratch))|]. intros checkedState _.
    split; [split;left;assumption|]. intros last _. exact I.
  - exact (unrelated _ _ _ (found _ check _ _ Find Above Special)).
Qed.

Definition Inside c s :=
  controlSafeb (W 1) unchanged c = true /\ Flag (heap s) = W 1.
Lemma preserve k c s t :
  Inside c s -> step P (exec P k) c s = Ok (Normal,t) -> Flag (heap t) = W 1.
Proof.
  intros [Good Open] Run.
  refine (eq_trans _ Open). rewrite <- exec_unroll in Run.
  exact (exec_control_preserved _ _ _ _ closed c s Normal t Good Run).
Qed.
Theorem reached fuel initial owner k c s :
  site fuel initial owner k c s ->
  (outside owner = true /\ Route k c s) \/ Inside c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - left. exact (conj root (entry _ _ _ _ Lookup root)).
  - destruct IH as [[Above [One Two]]|[Good Open]].
    + left. exact (conj Above One).
    + cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
      right. exact (conj A Open).
  - destruct IH as [[Above [One Two]]|[Good Open]].
    + left. exact (conj Above (Two mid Prefix)).
    + cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
      right. exact (conj B (preserve k c s mid (conj A Open) Prefix)).
  - destruct IH as [[Above [One Two]]|[Good Open]].
    + left. split;[exact Above|]. destruct b;assumption.
    + cbn [controlSafeb] in Good. apply andb_true_iff in Good as [A B].
      right. split;[destruct b;assumption|exact Open].
  - destruct IH as [[Above Quiet]|Good].
    + left. exact (conj Above (unrelated _ _ _ Quiet)).
    + right. exact Good.
  - destruct IH as [[Above Quiet]|Good].
    + left. exact (conj Above Quiet).
    + right. exact (conj (proj1 Good) (preserve k c s mid Good Prefix)).
  - assert (Choice : outside name = true \/ Entered name s).
    { destruct IH as [[Above RouteAt]|Good];[exact RouteAt|right;exact Good]. }
    destruct Choice as [Above|[Keep Open]].
    + left. exact (conj Above (entry _ _ _ _ Lookup Above)).
    + right. exact (conj (closed name fd Keep Lookup) Open).
Qed.
Theorem opened fuel initial owner k c s :
  site fuel initial owner k c s -> outside owner = false -> Flag (heap s) = W 1.
Proof.
  intros Path InsideOnly. destruct (reached _ _ _ _ _ _ Path) as [[No _]|[_ Good]].
  - rewrite InsideOnly in No. discriminate.
  - exact Good.
Qed.
Theorem returned fuel initial owner k outputs name args s values replies t :
  site fuel initial owner (Datatypes.S k) (Call outputs name args) s ->
  outside owner = false ->
  invoke P (exec P k) name values s = Ok (replies,t) ->
  Flag (heap t) = W 1.
Proof.
  intros Path InsideOnly CallAt. destruct (reached _ _ _ _ _ _ Path) as [[No _]|[Good Open]].
  - rewrite InsideOnly in No. discriminate.
  - refine (eq_trans _ Open).
    exact (call_control_preserved _ _ _ k name values s replies t closed Good CallAt).
Qed.
End AguaLPendingSliceScratch.
