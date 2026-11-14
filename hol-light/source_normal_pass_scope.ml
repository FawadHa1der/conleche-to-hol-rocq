(* Successful source declaration validation supplies the raw scope needed
   by the exact positivity and class-seed table preservation proofs. *)
open Con_leche;;
open Source_block_decl_scope;;
open Source_eta_names_block;;
let SOURCE_BLOCK_PASS_DECLARATION_SCOPE = prove
 (`!r fe p isRec q. source_envScoped(source_flattenEnv fe) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   source_envScoped(source_flattenEnv(source_passEnv q)) /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers q) /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0))(source_passCtors q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(source_passFormers q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMERS_DECL_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\ca. source_closedWithParams(cv_lparams(FST ca))(cv_type(FST ca))))(source_passCtors q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members(source_passShape q))(source_passFormers q)`;
     `r:source_calls`;`env:kenv`;`env:kenv`;`source_passShape q`;
     `(source_passCtors q,source_passSorts q)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE];
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS]) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]]);;
let source_normal_pass_scope_theorems=[
 "SOURCE_BLOCK_PASS_DECLARATION_SCOPE",SOURCE_BLOCK_PASS_DECLARATION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL PASS SCOPE VERIFIED] %s\n%!" name)source_normal_pass_scope_theorems;;
