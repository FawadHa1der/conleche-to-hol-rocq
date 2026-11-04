(* Lambda telescopes recognized by the source identity-wrapper reader. *)
open Con_leche;;
open Source_syntax;;
open Source_prop_read;;
let SOURCE_INST1_ABOVE_BOUND = prove
 (`!e v k. source_bvarBound e<=k ==> source_inst1 v k e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BVARBOUND; UC_MAX_LE; SOURCE_PRE_LE; SOURCE_INST1; LE_0] THEN
  REPEAT(GEN_TAC ORELSE COND_CASES_TAC ORELSE STRIP_TAC) THEN
  ASM_REWRITE_TAC[injectivity "kexpr"] THEN
  ASM_MESON_TAC[LE_SUC_LT; LT_REFL; LT_TRANS]);;
let SOURCE_IS_LAMS = new_recursive_definition num_RECURSION
 `(!e body. source_isLams 0 e body <=> e=body) /\
  (!n e body. source_isLams (SUC n) e body <=> ?A b. e=ELam A b /\ source_isLams n b body)`;;
let SOURCE_LAMS_PROJECTION = prove
 (`!e k0 k j. source_lamProj k0 e=SOME (k,j) ==>
    ?n. k=k0+n /\ source_isLams n e (EBVar j) /\ j<k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LAM_PROJ; distinctness "option"] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[injectivity "option"; distinctness "option"; PAIR_EQ] THEN STRIP_TAC THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[SOURCE_IS_LAMS; ADD_CLAUSES] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`SUC k0`;`k:num`;`j:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `SUC n` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; SOURCE_IS_LAMS] THEN ASM_MESON_TAC[]]);;
let SOURCE_LAMS_INSTANTIATE = prove
 (`!n e body v k. source_isLams n e body ==>
    source_isLams n (source_inst1 v k e) (source_inst1 v (k+n) body)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_IS_LAMS; ADD_CLAUSES] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IS_LAMS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INST1; injectivity "kexpr"] THEN MAP_EVERY EXISTS_TAC [`source_inst1 v k A`;`source_inst1 v (SUC k) b`] THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL [`b:kexpr`;`body:kexpr`;`v:kexpr`;`SUC k`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_LAMS_LEVELS = prove
 (`!n e body ps us. source_isLams n e body ==>
    source_isLams n (source_instantiateLevels ps us e) (source_instantiateLevels ps us body)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_IS_LAMS; SOURCE_INSTANTIATELEVELS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INSTANTIATELEVELS] THEN ASM_MESON_TAC[]);;
let SOURCE_GET_D_INDEPENDENT = prove
 (`!xs i d d'. i<LENGTH xs ==> source_getD xs i d=source_getD xs i d'`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPEC `i:num` num_CASES) THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_GET_D; LENGTH; NOT_SUC; PRE; LT_SUC]);;
let source_identity_syntax_theorems = [
 "SOURCE_INST1_ABOVE_BOUND",SOURCE_INST1_ABOVE_BOUND;
 "SOURCE_LAMS_PROJECTION",SOURCE_LAMS_PROJECTION;
 "SOURCE_LAMS_INSTANTIATE",SOURCE_LAMS_INSTANTIATE;
 "SOURCE_LAMS_LEVELS",SOURCE_LAMS_LEVELS;
 "SOURCE_GET_D_INDEPENDENT",SOURCE_GET_D_INDEPENDENT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IDENTITY SYNTAX VERIFIED] %s\n%!" name) source_identity_syntax_theorems;;
