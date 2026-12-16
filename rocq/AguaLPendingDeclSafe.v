(** Checked exclusion list for EREC and CTL[129]. The footprint handles
    the byte-to-word ROM copy and masked control-array stores. The
    selected declaration wrappers may write IW, but their calls must
    remain within the listed alternatives at the recorded arities. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingDecode AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingDecode.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingDeclSafe.

Definition stable name := negb (existsb (String.eqb name)
  ["and_pin_ok";"basis_pin_hit";"block_caps_at";"block_caps_at_er_copy";"block_caps_at_er_copy_go";
   "block_caps_fin";"caps_parts";"caps_wr";"check";"check_a";
   "check_b";"check_basis_decl";"check_block";"check_block_inds";"check_block_pass";
   "check_block_rec";"check_block_tables";"check_block_tables_one";"check_block_tail";"check_block_tail_rec";
   "check_block_tele";"check_block_teles";"check_decl";"check_decl_axiom";"check_decl_defn";
   "check_decl_opaque";"check_decl_quot";"check_decl_thm";"check_div_mod_pin";"check_ind_decl";
   "check_reduce_pin";"check_struct_proj_table";"check_sum_tele";"check_sum_tele_slow";"class_fe_r";
   "class_fe_r_go";"class_fe_r_rec";"class_rec_ty_ok";"class_rec_tys_ok";"cons_block_ctors";
   "cons_block_inds";"cons_block_recs_push";"cons_block_recs_tf";"cons_sum_ctors";"ctor_info_rec";
   "cv_new";"cv_wr";"defn_div_gate";"dind_copy";"div_mod_env_guard";
   "dlp_copy";"er_from_iw";"er_from_iw_go";"er_put5";"erec_alloc";
   "erec_ci";"erec_cp";"erec_vg";"erec_wr1";"erec_wr2";
   "erec_wr3";"erec_wr4";"erec_wr5";"find_pinned";"find_pinned_cv";
   "gen_rec_check";"gen_rec_check_prep";"ind_block_to_erec";"ind_copy_go";"ind_info_rec";
   "ind_rec_copy";"install_decl_step";"install_fold_go";"install_fold_next";"install_step";
   "install_step_go";"install_value";"intern_all_pins";"intern_pin_sets";"is_none";
   "is_some";"lh_er_copy";"lv_zero_caps";"of_reduce_ax_ok";"of_reduce_pin_a";
   "pci_ctor";"pci_defn";"pci_ind";"pci_mk";"pci_plain";
   "pci_rec";"proj_a";"proj_b";"proj_wr";"promote_caps";
   "promote_ci";"promote_ci_list";"promote_cv";"promote_e_list";"promote_fire";
   "promote_l_list";"promote_n_list";"promote_new";"promote_new_consts";"promote_new_tables";
   "promote_proj_table";"promote_proj_tables";"promote_rule";"promote_rules";"promote_slice";
   "promote_vg";"ps_at";"quot_pin_hit";"rci_block";"rci_block_to";
   "rci_caps";"rci_ci";"rci_cv";"rci_lvls_to";"rci_name_sl";
   "rci_names_to";"rci_rule";"rci_rules_to";"rec_block";"rec_info_rec";
   "reduce_elem_ok";"reduce_op_cv_a";"reduce_stored_ok";"rom_and_pin";"rom_basis_decls";
   "rom_basis_decls_a";"rom_ci";"rom_cv";"rom_exprs_to";"rom_lists_to";
   "rom_pins_to";"rom_sets_to";"rom_tpairs_to";"rom_tpins_to";"rule_copy";
   "rule_wr";"rules_to_erec";"rules_to_erec_go";"std_ax_family";"std_axiom_ok";
   "sum_rules";"sum_rules_go";"tgt_rule_nested";"tgt_stored_rules";"tgt_stored_rules_remap";
   "trust_compiler_ok";"vg_wr"]).

Lemma pool_safe :
  arrayProgramSafeb 136 stable AguaCheckerSourceProgram = true /\
  controlProgramSafeb (W 129) stable AguaCheckerSourceProgram = true.
Proof. vm_compute. split; reflexivity. Qed.

Definition driver name := existsb (String.eqb name)
  ["check_basis_decl";"check_decl";"check_decl_axiom";"check_decl_defn";
   "check_decl_opaque";"check_decl_quot";"check_decl_thm";"check_div_mod_pin";
   "check_reduce_pin";"defn_div_gate";"div_mod_env_guard";"find_pinned";
   "find_pinned_cv";"of_reduce_ax_ok";"of_reduce_pin_a";"quot_pin_hit";
   "rci_block";"rci_block_to";"reduce_elem_ok";"reduce_op_cv_a";
   "reduce_stored_ok";"rom_basis_decls";"rom_basis_decls_a";"rom_ci";
   "std_ax_family";"std_axiom_ok";"trust_compiler_ok"].

Definition residual name n :=
  ((String.eqb name "rci_ci" || String.eqb name "rom_cv") && Nat.eqb n 1) ||
  (String.eqb name "check_ind_decl" && Nat.eqb n 4).
Definition supported name n :=
  stable name || (driver name || (residual name n ||
  ((String.eqb name "erec_ci" && Nat.eqb n 2) ||
   (String.eqb name "ind_block_to_erec" && Nat.eqb n 1)))).

Fixpoint fits c :=
  match c with
  | Skip | Assign _ _ | Return _ | Stop _ => true
  | St64 a _ _ => Nat.eqb a 200
  | Seq x y | Ite _ x y => fits x && fits y
  | Call _ name args => supported name (List.length args)
  | _ => false
  end.
Definition check (p : program) :=
  forallb (fun entry => negb (driver (fst entry)) || fits (body (snd entry))) p.
Lemma driver_safe : check AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Lemma checked p :
  check p = true -> forall name fd, driver name = true ->
    lookup p name = Some fd -> fits (body fd) = true.
Proof.
  induction p as [|[key entry] rest IH]; intros Program name fd Allowed Lookup; [discriminate|].
  cbn [check forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb name key) eqn:Equal.
  - apply String.eqb_eq in Equal. subst name. injection Lookup as Same. subst fd.
    rewrite Allowed in Head. exact Head.
  - exact (IH Tail name fd Allowed Lookup).
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem stable_pool name k args s values t :
  stable name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) -> erecP (heap t) = erecP (heap s).
Proof.
  intros Safe Call. destruct pool_safe as [Arrays Controls].
  pose proof (call_array_preserved 136 stable AguaCheckerSourceProgram k name args s values t
    (array_program_closed _ _ _ Arrays) Safe Call (tier0 136) eq_refl) as Words.
  pose proof (call_control_preserved (W 129) stable AguaCheckerSourceProgram k name args s values t
    (control_program_closed _ _ _ Controls) Safe Call) as Cell.
  unfold ControlPreserved in Cell. unfold erecP, erecTop. rewrite Words, Cell. reflexivity.
Qed.

End AguaLPendingDeclSafe.
Print Assumptions AguaLPendingDeclSafe.stable_pool.
Print Assumptions AguaLPendingDeclSafe.driver_safe.
