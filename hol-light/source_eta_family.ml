(* Eta is assembled per former. Old families use actual stored constructor
   names and retained heads; new families use the accepted carrier proof. *)
open Con_leche;;
open Source_eta_names;;
let SOURCE_ETA_FAMILY = new_definition
 `source_etaFamily S cval env tn former caps <=> !c ctor np nf.
   Env_find env c=SOME(CICtor ctor np nf) /\
   caps_eta caps /\ caps_etaCtor caps=c /\ ~(MEM tn source_reservedBasisNames) /\ ~(MEM c source_reservedBasisNames) /\
   cv_lparams ctor=cv_lparams former ==>
   !phi us vs xs ps major. LENGTH us=LENGTH(cv_lparams ctor) /\ LENGTH vs=LENGTH(cv_lparams former) /\
    uc_equivList us vs=SOME T /\ LENGTH xs=np+nf /\ LENGTH ps=caps_etaParams caps /\
    spine_slots S(source_projectionHead S cval env phi c us)xs /\
    spine_slots S(source_projectionHead S cval env phi tn vs)ps /\
    st_IsTy S(spine_apps S(source_projectionHead S cval env phi tn vs)ps) /\
    st_mem S major(spine_apps S(source_projectionHead S cval env phi tn vs)ps) /\
    ~(spine_apps S(source_projectionHead S cval env phi c us)xs=st_pt S) /\ ~(major=st_pt S) /\
    ALL2(source_weakEq S)(rule_take(caps_etaParams caps)xs)ps /\
    ALL2(source_weakEq S)(rule_drop(caps_etaParams caps)xs)
     (MAP(\i. st_field S(SUC i)major)(source_indices(caps_etaFields caps))) ==>
    spine_apps S(source_projectionHead S cval env phi c us)xs=major`;;
let SOURCE_ETA_VALUES_FAMILIES = prove
 (`!S cval env. source_etaValues S cval env <=>
   !tn former caps. Env_find env tn=SOME(CIIndAll former caps) ==> source_etaFamily S cval env tn former caps`,
  REWRITE_TAC[SOURCE_ETA_VALUES;SOURCE_ETA_FAMILY] THEN MESON_TAC[]);;
let SOURCE_OLD_ETA_FAMILY = prove
 (`!S cval env reading installed tn former caps.
   source_etaValues S cval env /\ source_etaNames env env /\ source_lookupGrowth env installed /\
   Env_find env tn=SOME(CIIndAll former caps) /\
   (!n ci phi us. Env_find env n=SOME ci ==> source_projectionHead S reading installed phi n us=source_projectionHead S cval env phi n us) ==>
   source_etaFamily S reading installed tn former caps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_FAMILY] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env c=SOME(CICtor ctor np nf)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ETA_NAMES;SOURCE_LOOKUP_GROWTH;injectivity "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_projectionHead S reading installed phi c us=source_projectionHead S cval env phi c us /\
    source_projectionHead S reading installed phi tn vs=source_projectionHead S cval env phi tn vs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_etaValues S cval env` THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;
let source_eta_family_theorems=[
 "SOURCE_ETA_VALUES_FAMILIES",SOURCE_ETA_VALUES_FAMILIES;
 "SOURCE_OLD_ETA_FAMILY",SOURCE_OLD_ETA_FAMILY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA FAMILY VERIFIED] %s\n%!" name)source_eta_family_theorems;;
