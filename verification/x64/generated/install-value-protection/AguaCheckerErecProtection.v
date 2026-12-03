From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLErecPreserved.
From ConLeche Require Import AguaLErecProtection.
From ConLeche Require Import AguaLErecProtectionCalls.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations AguaL AguaLErecPreserved AguaLErecProtection AguaLErecProtectionCalls.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checker_erec_protected_calls name:=existsb(String.eqb name)["ab_fvb";"all_level_params_defined";"alpd_go";"alpd_ls";"apd_clear";"apd_find";"apd_put";"app_find";"app_push";"bb_go";"bb_memo";"bb_node";"bm_clear";"bm_find";"bm_put";"bvar_b";"bvar_find";"bvar_push";"char_of_nat_ty_ok";"char_ty_ok";"const_e";"const_find";"const_push";"consts_resolve_ffast";"cr_leaf";"cr_lit_pins";"crf_go";"crm_clear";"crm_find";"crm_put";"cv_lps";"der_b";"der_bv";"e_view";"env_find";"env_ix";"env_push";"env_row_get";"env_row_set";"er_copy";"er_to_iw";"fm_clear";"fm_find";"fm_put";"fr_go";"fr_memo";"fr_node";"has_fvar_fast";"has_str_lit_go";"install_header";"install_value_guards";"intern_app";"intern_bvar";"intern_const";"intern_ls";"intern_param";"intern_sort";"intern_succ";"is_str_lit";"iw_alloc";"limbs_eq";"list_cons_ty_ok";"list_nil_ty_ok";"list_ty_ok";"lit_hash";"loose_bvars_bounded_fast";"ls_find";"ls_match";"ls_node";"ls_push";"lv_apd";"lv_mem";"lv_node";"mk_app";"nat_ind_ok";"nat_lit_supported";"nat_succ_ok";"nat_zero_ok";"param_find";"param_push";"pin_at";"pin_found";"pin_word";"reserved_contains";"reserved_from";"sl_contains";"sl_nodup";"sort_find";"sort_push";"str_cv";"str_lit_supported";"str_ls1";"str_param_sort";"str_sup_1";"str_sup_2";"str_sup_3";"str_sup_4";"str_sup_5";"str_sup_6";"str_sup_7";"string_of_list_ty_ok";"string_ty_ok";"succ_find";"succ_push";"ue_mentions_go";"unresolved_consts_error"].
Theorem checker_erec_protected_program:
 programCheck checker_erec_protected_calls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Definition checker_erec_protected_closed:=
 checked_closed checker_erec_protected_calls AguaCheckerSourceProgram checker_erec_protected_program.
Lemma checker_erec_protected_install_header:
 checker_erec_protected_calls "install_header"=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checker_erec_protected_install_value_guards:
 checker_erec_protected_calls "install_value_guards"=true.
Proof. vm_compute;reflexivity. Qed.
Lemma checker_erec_protected_env_push:
 checker_erec_protected_calls "env_push"=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke checker_erec_protected_calls.
Theorem checker_install_header_erec_preserved fuel arguments s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_header" arguments s=Ok(values,final)->
 ErecPreserved(heap s)(heap final).
Proof.
 intro Run;apply(protected_call checker_erec_protected_calls AguaCheckerSourceProgram fuel "install_header" arguments s values final
  checker_erec_protected_closed);[exact checker_erec_protected_install_header|exact Run].
Qed.
Print Assumptions checker_install_header_erec_preserved.
Theorem checker_install_value_guards_erec_preserved fuel arguments s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_value_guards" arguments s=Ok(values,final)->
 ErecPreserved(heap s)(heap final).
Proof.
 intro Run;apply(protected_call checker_erec_protected_calls AguaCheckerSourceProgram fuel "install_value_guards" arguments s values final
  checker_erec_protected_closed);[exact checker_erec_protected_install_value_guards|exact Run].
Qed.
Print Assumptions checker_install_value_guards_erec_preserved.
Theorem checker_env_push_erec_preserved fuel arguments s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"env_push" arguments s=Ok(values,final)->
 ErecPreserved(heap s)(heap final).
Proof.
 intro Run;apply(protected_call checker_erec_protected_calls AguaCheckerSourceProgram fuel "env_push" arguments s values final
  checker_erec_protected_closed);[exact checker_erec_protected_env_push|exact Run].
Qed.
Print Assumptions checker_env_push_erec_preserved.
