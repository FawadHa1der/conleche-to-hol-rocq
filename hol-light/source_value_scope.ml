(* Scoped stored declarations survive the exact checked value stages. *)
open Con_leche;;
open Source_constants;;
open Source_declaration_checks;;
open Source_value_install;;
let SOURCE_CONSTANT_SCOPED = new_definition
 `source_constantScoped ci <=> source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci)) /\
    (!v. const_value ci=SOME v ==> source_closedWithParams (cv_lparams(toConstantVal ci)) v)`;;
let SOURCE_ENV_SCOPED = new_definition
 `source_envScoped env <=> !c ci. Env_find env c=SOME ci ==> source_constantScoped ci`;;
let SOURCE_SCOPE_EMPTY = prove
 (`source_envScoped Env_empty`,
  REWRITE_TAC[SOURCE_ENV_SCOPED; ENV_EMPTY; ENV_FIND; env_consts; find_const; distinctness "option"]);;
let SOURCE_SCOPE_CONS = prove
 (`!env ci. source_envScoped env /\ source_constantScoped ci ==>
    source_envScoped (MK_env (CONS ci (env_consts env)) (env_tables env))`,
  REWRITE_TAC[SOURCE_ENV_SCOPED] THEN MESON_TAC[SOURCE_LOOKUP_FRESH_ENTRY]);;
let SOURCE_SCOPE_CHECKED = prove
 (`!r env cv value ci. toConstantVal ci=cv /\ (!v. const_value ci=SOME v ==> v=value) /\
    source_checkConstantVal r env cv=INR T /\ source_checkValue r env cv value=INR T ==> source_constantScoped ci`,
  REWRITE_TAC[SOURCE_CONSTANT_SCOPED] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE; SOURCE_CHECK_VALUE_SCOPE]);;
let SOURCE_SCOPE_DEFN = prove
 (`!r env cv value hint out. source_envScoped env /\ source_checkConstantVal r env cv=INR T /\
    source_checkDefnVal r env cv value hint=INR out ==> source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SCOPE_CHECKED THEN
  MAP_EVERY EXISTS_TAC [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`] THEN
  ASM_REWRITE_TAC[toConstantVal; const_value; injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_SCOPE_OPAQUE = prove
 (`!r env cv value out. source_envScoped env /\ source_checkConstantVal r env cv=INR T /\
    source_checkOpaqueVal r env cv value=INR out ==> source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SCOPE_CHECKED THEN
  MAP_EVERY EXISTS_TAC [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`] THEN
  ASM_REWRITE_TAC[toConstantVal; const_value; distinctness "option"]);;
let SOURCE_SCOPE_THEOREM = prove
 (`!r env cv value out. source_envScoped env /\ source_checkConstantVal r env cv=INR T /\
    source_checkThmVal r env cv value=INR out ==> source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SCOPE_CHECKED THEN
  MAP_EVERY EXISTS_TAC [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`] THEN
  ASM_REWRITE_TAC[toConstantVal; const_value; distinctness "option"]);;
let SOURCE_SCOPE_DECLARATION = prove
 (`!env. source_envScoped env ==> !c ci. Env_find env c=SOME ci ==>
    source_closedWithParams (cv_lparams(toConstantVal ci)) (cv_type(toConstantVal ci))`,
  REWRITE_TAC[SOURCE_ENV_SCOPED; SOURCE_CONSTANT_SCOPED] THEN MESON_TAC[]);;
let SOURCE_SCOPE_DEFINITION = prove
 (`!env. source_envScoped env ==> !c cv value hint. Env_find env c=SOME(CIDefn cv value hint) ==>
    source_closedWithParams (cv_lparams cv) value`,
  REWRITE_TAC[SOURCE_ENV_SCOPED; SOURCE_CONSTANT_SCOPED] THEN
  MESON_TAC[toConstantVal; const_value]);;
let source_value_scope_theorems = [
 "SOURCE_SCOPE_EMPTY",SOURCE_SCOPE_EMPTY;
 "SOURCE_SCOPE_CONS",SOURCE_SCOPE_CONS;
 "SOURCE_SCOPE_CHECKED",SOURCE_SCOPE_CHECKED;
 "SOURCE_SCOPE_DEFN",SOURCE_SCOPE_DEFN;
 "SOURCE_SCOPE_OPAQUE",SOURCE_SCOPE_OPAQUE;
 "SOURCE_SCOPE_THEOREM",SOURCE_SCOPE_THEOREM;
 "SOURCE_SCOPE_DECLARATION",SOURCE_SCOPE_DECLARATION;
 "SOURCE_SCOPE_DEFINITION",SOURCE_SCOPE_DEFINITION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE VALUE SCOPE VERIFIED] %s\n%!" name) source_value_scope_theorems;;
