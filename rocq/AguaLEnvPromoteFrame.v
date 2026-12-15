(** The four roots below and their actual callees preserve EREC and CTL[129].
    promote_cv, promote_slice and the three recursive record writers are
    intentionally outside this set. Their allocations require a prefix proof. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLErecPreserved AguaLErecProtection
  AguaLErecProtectionCalls AguaLEnvRecReadback AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLErecPreserved AguaLErecProtection
  AguaLErecProtectionCalls AguaLEnvRecReadback.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLEnvPromoteFrame.

Definition allowed name := existsb (String.eqb name)
  ["app_find"; "app_push"; "bvar_find"; "bvar_push"; "const_find"; "const_push"; "cv_rd";
   "der_b"; "e_view"; "forall_find"; "forall_push"; "fvar_find"; "fvar_push"; "imax_find";
   "imax_push"; "intern_app"; "intern_bvar"; "intern_const"; "intern_forall"; "intern_fvar";
   "intern_imax"; "intern_lam"; "intern_letE"; "intern_lit"; "intern_lit_str"; "intern_ls";
   "intern_max"; "intern_nanon"; "intern_nnum"; "intern_nstr"; "intern_param"; "intern_proj";
   "intern_sort"; "intern_succ"; "intern_zero"; "lam_find"; "lam_push"; "letE_find";
   "letE_push"; "limbs_eq"; "lit_find"; "lit_find_str"; "lit_hash"; "lit_match";
   "lit_match_str"; "lit_push"; "lit_push_str"; "ls_find"; "ls_match"; "ls_node"; "ls_push";
   "lv_node"; "max_find"; "max_push"; "mk_app"; "mk_forall"; "mk_lam"; "mk_let"; "mk_proj";
   "nanon_find"; "nanon_push"; "nnum_find"; "nnum_push"; "nstr_find"; "nstr_match";
   "nstr_push"; "param_find"; "param_push"; "pe_app"; "pe_arm"; "pe_clear"; "pe_const";
   "pe_find"; "pe_forall"; "pe_lam"; "pe_let"; "pe_lit"; "pe_proj"; "pe_put"; "pi_app";
   "pi_bvar"; "pi_const"; "pi_forall"; "pi_fvar"; "pi_imax"; "pi_lam"; "pi_let"; "pi_lit";
   "pi_lit_str"; "pi_ls"; "pi_max"; "pi_nanon"; "pi_nnum"; "pi_nstr"; "pi_param"; "pi_proj";
   "pi_sort"; "pi_succ"; "pi_zero"; "pl_arm"; "pl_clear"; "pl_find"; "pl_put"; "pls_arm";
   "pls_clear"; "pls_find"; "pls_put"; "pn_arm"; "pn_clear"; "pn_find"; "pn_put";
   "pool_alloc0"; "pool_copy0"; "proj_find"; "proj_push"; "promote_clear"; "promote_e";
   "promote_l"; "promote_l_pool"; "promote_ls"; "promote_n"; "sort_find"; "sort_push";
   "succ_find"; "succ_push"; "zero_find"; "zero_push"].

Lemma program_safe : programCheck allowed AguaCheckerSourceProgram = true.
Proof. vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.

Theorem frame name fuel args s values t :
  allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    name args s = Ok (values,t) ->
  ErecPreserved (heap s) (heap t).
Proof.
  intros Member Run.
  exact (protected_call allowed AguaCheckerSourceProgram fuel name args s values t
    (checked_closed _ _ program_safe) Member Run).
Qed.

Lemma keep name fuel args s values t :
  allowed name = true ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    name args s = Ok (values,t) ->
  active (heap t) = active (heap s).
Proof.
  intros Member Run. destruct (frame name fuel args s values t Member Run) as [Words Top].
  unfold active. rewrite Words, Top. reflexivity.
Qed.

End AguaLEnvPromoteFrame.
