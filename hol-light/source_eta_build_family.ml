(* Eta construction strengthens comparison-only eta: it supplies actual
   constructor slots and reconstruction for projected fields. *)
open Con_leche;;
open Source_projection_types;;
open Source_major;;
open Source_nat_growth;;
let SOURCE_ETA_BUILD_FAMILY = new_definition
 `source_etaBuildFamily S cval env tn former caps <=>
   caps_eta caps ==>
   (?ctor np nf. Env_find env(caps_etaCtor caps)=SOME(CICtor ctor np nf) /\
     cv_lparams ctor=cv_lparams former) /\
   !phi us params major. LENGTH params=caps_etaParams caps /\
    spine_slots S(source_projectionHead S cval env phi tn us)params /\
    st_IsTy S(spine_apps S(source_projectionHead S cval env phi tn us)params) /\
    st_mem S major(spine_apps S(source_projectionHead S cval env phi tn us)params) /\
    ~(major=st_pt S) ==>
    spine_slots S(source_projectionHead S cval env phi(caps_etaCtor caps)us)
      (APPEND params(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps)))) /\
    spine_apps S(source_projectionHead S cval env phi(caps_etaCtor caps)us)
      (APPEND params(MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps))))=major`;;
let SOURCE_ETA_BUILD_VALUES = new_definition
 `source_etaBuildValues S cval env <=>
   !tn former caps. Env_find env tn=SOME(CIIndAll former caps) ==>
    source_etaBuildFamily S cval env tn former caps`;;
let SOURCE_ETA_BUILD_VALUES_EMPTY = prove
 (`!S cval. source_etaBuildValues S cval Env_empty`,
  REWRITE_TAC[SOURCE_ETA_BUILD_VALUES;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_OLD_ETA_BUILD_FAMILY = prove
 (`!S cval env reading installed tn former caps.
   source_etaBuildValues S cval env /\ source_lookupGrowth env installed /\
   Env_find env tn=SOME(CIIndAll former caps) /\
   (!n ci phi us. Env_find env n=SOME ci ==>
    source_projectionHead S reading installed phi n us=source_projectionHead S cval env phi n us) ==>
   source_etaBuildFamily S reading installed tn former caps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_etaBuildFamily S cval env tn former caps` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_ETA_BUILD_VALUES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ETA_BUILD_FAMILY] THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th->MP_TAC(MATCH_MP th(ASSUME `caps_eta caps`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))
    ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC[`ctor:constant_val`;`np:num`;`nf:num`] THEN ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_projectionHead S reading installed phi tn us=source_projectionHead S cval env phi tn us /\
    source_projectionHead S reading installed phi(caps_etaCtor caps)us=
    source_projectionHead S cval env phi(caps_etaCtor caps)us` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_eta_build_family_theorems=[
 "SOURCE_ETA_BUILD_VALUES_EMPTY",SOURCE_ETA_BUILD_VALUES_EMPTY;
 "SOURCE_OLD_ETA_BUILD_FAMILY",SOURCE_OLD_ETA_BUILD_FAMILY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ETA BUILD FAMILY VERIFIED] %s\n%!" name)source_eta_build_family_theorems;;
