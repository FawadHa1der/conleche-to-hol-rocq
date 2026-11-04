(* Every pinned basis signature carries exactly its declared universe parameters. *)
open Con_leche;;
open Source_parameters;;
open Source_constants;;
open Source_value_scope;;
open Source_basis_stage;;
let SOURCE_BASIS_SCOPED = prove
 (`!kind. ALL source_constantScoped (source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS; ALL; SOURCE_CONSTANT_SCOPED; SOURCE_CLOSED_WITH_PARAMS;
    eqCI; eqType; e_reflRaw; e_recRaw; e_reflType; e_recType; e_recMotive; e_recMinor;
    e_u; e_u1; e_ap2; e_ap3; e_eqConst; e_reflConst;
    n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; n_natT; n_recType; n_recMotive; n_recSucc;
    emptyCI; falseCI; z_emptyRec; z_falseRec; z_recRaw; z_recType;
    q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; q_type; q_mkType; q_liftType; q_indType; q_soundType;
    q_rel; q_liftF; q_liftH; q_indMotive; q_indMinor; q_u; q_v; q_ap2; q_ap3; q_quotConst; q_mkConst; q_eqConst;
    toConstantVal; cv_lparams; cv_type; const_value; distinctness "option";
    SOURCE_EXPR_PARAMS; SOURCE_LEVEL_PARAMS; SOURCE_FVARRANGE; SOURCE_BVARBOUND; ALL; MEM] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_BASIS_FOLD_SCOPE = prove
 (`!ds env. ALL source_constantScoped ds /\ source_envScoped env ==>
    source_envScoped (source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL; SOURCE_BASIS_INSTALLED] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[n_add] THEN MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[]);;
let SOURCE_BASIS_SCOPE = prove
 (`!env kind out. source_envScoped env /\ source_checkBasis env kind=INR out ==> source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_FOLD_SCOPE THEN ASM_REWRITE_TAC[SOURCE_BASIS_SCOPED]);;
let SOURCE_BASIS_SCOPE_EMPTY = prove
 (`!kind out. source_checkBasis Env_empty kind=INR out ==> source_envScoped out`,
  MESON_TAC[SOURCE_BASIS_SCOPE; SOURCE_SCOPE_EMPTY]);;
let source_basis_scope_theorems = [
 "SOURCE_BASIS_SCOPED",SOURCE_BASIS_SCOPED;
 "SOURCE_BASIS_FOLD_SCOPE",SOURCE_BASIS_FOLD_SCOPE;
 "SOURCE_BASIS_SCOPE",SOURCE_BASIS_SCOPE;
 "SOURCE_BASIS_SCOPE_EMPTY",SOURCE_BASIS_SCOPE_EMPTY];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BASIS SCOPE VERIFIED] %s\n%!" name) source_basis_scope_theorems;;
