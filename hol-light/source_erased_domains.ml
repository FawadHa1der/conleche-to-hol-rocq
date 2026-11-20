(* Telescope domain extraction depends on erased source expressions and
   erased supplied variables; annotation changes cannot alter its run. *)
open Con_leche;;
open Source_class_generate;;
open Source_canonical_erasure;;
let SOURCE_ERASE_TARGET_DOMAINS = prove
 (`!xs e. source_optionMap(MAP source_eraseFVarTys)(source_targetPiDomsWith xs e)=
   source_targetPiDomsWith(MAP source_eraseFVarTys xs)(source_eraseFVarTys e)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_TARGET_PI_DOMS_WITH;SOURCE_OPTION_MAP];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[MAP;SOURCE_TARGET_PI_DOMS_WITH;SOURCE_OPTION_MAP;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN
  REWRITE_TAC[GSYM SOURCE_ERASE_FVAR_TYS;GSYM SOURCE_ERASE_INSTANTIATE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `source_inst1 h 0 a1`) THEN
  STRUCT_CASES_TAC(ISPEC `source_targetPiDomsWith t(source_inst1 h 0 a1)`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;MAP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;MAP]);;
let SOURCE_TARGET_DOMAINS_ERASED_EQ = prove
 (`!xs ys e f ds.
   MAP source_eraseFVarTys xs=MAP source_eraseFVarTys ys /\
   source_eraseFVarTys e=source_eraseFVarTys f /\ source_targetPiDomsWith xs e=SOME ds ==>
   ?es. source_targetPiDomsWith ys f=SOME es /\ MAP source_eraseFVarTys ds=MAP source_eraseFVarTys es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_optionMap(MAP source_eraseFVarTys)(source_targetPiDomsWith ys f)=SOME(MAP source_eraseFVarTys ds)` MP_TAC THENL
   [REWRITE_TAC[SOURCE_ERASE_TARGET_DOMAINS] THEN
    MP_TAC(SPECL[`xs:kexpr list`;`e:kexpr`]SOURCE_ERASE_TARGET_DOMAINS) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]]);;
let source_erased_domains_theorems=[
 "SOURCE_ERASE_TARGET_DOMAINS",SOURCE_ERASE_TARGET_DOMAINS;
 "SOURCE_TARGET_DOMAINS_ERASED_EQ",SOURCE_TARGET_DOMAINS_ERASED_EQ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ERASED DOMAINS VERIFIED] %s\n%!" name)source_erased_domains_theorems;;
