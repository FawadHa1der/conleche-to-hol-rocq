(* Exact basis installation introduces no enabled eta metadata and
   retains both heads of every previously constructed eta family. *)
open Con_leche;;
open Source_eta_build_family;;
open Source_eta_names_basis;;
open Source_basis_heads;;
open Source_basis_native;;
open Source_basis_stage;;
let SOURCE_BASIS_ENABLED_ETA_OLD = prove
 (`!ds env tn former caps.
   ALL(\ci. !cv cs. ci=CIIndAll cv cs ==> ~caps_eta cs)ds /\
   Env_find(source_basisInstalled ds env)tn=SOME(CIIndAll former caps) /\ caps_eta caps ==>
   Env_find env tn=SOME(CIIndAll former caps)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_INSTALLED;ALL] THENL
   [MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find(n_add h env)tn=SOME(CIIndAll former caps)` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[n_add;ENV_FIND;env_consts;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[ENV_FIND]);;
let SOURCE_ETA_BUILD_VALUES_BASIS = prove
 (`!kind S cval env out.
   source_etaBuildValues S cval env /\ source_checkBasis env kind=INR out ==>
   source_etaBuildValues S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_ETA_BUILD_VALUES] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `caps_eta caps` THENL
   [ALL_TAC;ASM_REWRITE_TAC[SOURCE_ETA_BUILD_FAMILY]] THEN
  SUBGOAL_THEN `Env_find env tn=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [(let run=REWRITE_RULE[SOURCE_CHECK_BASIS_RUN](ASSUME `source_checkBasis env kind=INR out`) in
    let out_eq=CONJUNCT2(CONJUNCT2 run) in
    ACCEPT_TAC(MATCH_MP(SPECL[`source_basisDeclarations kind`;`env:kenv`;`tn:kname`;`former:constant_val`;`caps:ind_caps`]
      SOURCE_BASIS_ENABLED_ETA_OLD)
      (CONJ(SPEC `kind:basis_kind` SOURCE_BASIS_NO_ETA)
       (CONJ(REWRITE_RULE[out_eq](ASSUME `Env_find out tn=SOME(CIIndAll former caps)`))
        (ASSUME `caps_eta caps`)))));ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_OLD_ETA_BUILD_FAMILY THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_CHECK_BASIS_RUN](ASSUME `source_checkBasis env kind=INR out`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BASIS_LOOKUP_GROWTH THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_BASIS_OLD_HEAD THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[distinctness "option"]]);;
let source_eta_build_basis_theorems=[
 "SOURCE_BASIS_ENABLED_ETA_OLD",SOURCE_BASIS_ENABLED_ETA_OLD;
 "SOURCE_ETA_BUILD_VALUES_BASIS",SOURCE_ETA_BUILD_VALUES_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA BUILD BASIS VERIFIED] %s\n%!" name)source_eta_build_basis_theorems;;
