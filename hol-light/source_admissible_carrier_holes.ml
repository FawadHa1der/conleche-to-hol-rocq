(* Admissible full-arity hole values retain the actual fitting index
   spine. Off its domain they are bounded by the installed true value,
   rather than assuming a projection law for erased index tuples. *)
open Con_leche;;
open Source_stored_group_values;;
open Source_stored_lfp_data;;
open Source_hole_values;;
open Source_field_towers;;
let SOURCE_LFP_HOLE_ADMISSIBLE = new_definition
 `source_lfpHoleAdmissible S D phi params (b:num) m G value <=> !vs y.
   LENGTH vs=LENGTH(source_lfpIndices D m) /\ st_mem S y(spine_apps S value vs) ==>
   (source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)vs ==>
     G b m(source_tupW S(source_lfpIndexLevel D phi m)vs)y) /\
   (~source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)vs ==>
     st_mem S y(spine_apps S(source_lfpHole S D phi params(source_lfpCarrier S D phi params)m)vs))`;;
let SOURCE_LFP_FITTED_INDEX_MEMBER = prove
 (`!S D phi params m vs. SetTheory S /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)vs ==>
   st_mem S(source_tupW S(source_lfpIndexLevel D phi m)vs)(source_lfpIndexSpace S D phi params m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_INDEX_SPACE] THEN
  ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN EXISTS_TAC `vs:V list` THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_HOLE_ADMISSIBLE_TRUE = prove
 (`!S D phi params b m G. SetTheory S /\
   (!idx y. st_mem S idx(source_lfpIndexSpace S D phi params m) /\
    st_mem S y(st_app S(source_lfpCarrier S D phi params m)idx) ==> G b m idx y) ==>
   source_lfpHoleAdmissible S D phi params b m G(source_lfpHole S D phi params(source_lfpCarrier S D phi params)m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_HOLE_ADMISSIBLE] THEN
  MAP_EVERY X_GEN_TAC[`vs:V list`;`y:V`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_FITTED_INDEX_MEMBER THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
       `phi:kname->num`;`params:num->V`;`vs:V list`;
       `\xs:V list. st_app S(source_lfpCarrier S D phi params m)(source_tupW S(source_lfpIndexLevel D phi m)xs)`]
        SOURCE_HOLE_FAMILY_APP) THEN ASM_REWRITE_TAC[GSYM SOURCE_LFP_HOLE;ETA_AX] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_HOLE_ADMISSIBLE_BELOW = prove
 (`!S D phi params b m G value. SetTheory S /\ source_lfpHoleAdmissible S D phi params b m G value /\
   (!idx y. G b m idx y ==> st_mem S y(st_app S(source_lfpCarrier S D phi params m)idx)) ==>
   !vs y. LENGTH vs=LENGTH(source_lfpIndices D m) /\ st_mem S y(spine_apps S value vs) ==>
    st_mem S y(spine_apps S(source_lfpHole S D phi params(source_lfpCarrier S D phi params)m)vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`vs:V list`;`y:V`] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_lfpHoleAdmissible S D phi params b m G value`) THEN
  REWRITE_TAC[SOURCE_LFP_HOLE_ADMISSIBLE] THEN DISCH_THEN(MP_TAC o SPECL[`vs:V list`;`y:V`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)vs` THENL
   [ALL_TAC;ASM_MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_LFP_HOLE] THEN ASM_SIMP_TAC[SOURCE_HOLE_FAMILY_APP] THEN ASM_MESON_TAC[]);;
let SOURCE_LFP_HOLE_ADMISSIBLE_MONO = prove
 (`!S D phi params b m G G' value. source_lfpHoleAdmissible S D phi params b m G value /\
   (!idx y. G b m idx y ==> G' b m idx y) ==> source_lfpHoleAdmissible S D phi params b m G' value`,
  REWRITE_TAC[SOURCE_LFP_HOLE_ADMISSIBLE] THEN MESON_TAC[]);;
let source_admissible_carrier_holes_theorems=[
 "SOURCE_LFP_FITTED_INDEX_MEMBER",SOURCE_LFP_FITTED_INDEX_MEMBER;
 "SOURCE_LFP_HOLE_ADMISSIBLE_TRUE",SOURCE_LFP_HOLE_ADMISSIBLE_TRUE;
 "SOURCE_LFP_HOLE_ADMISSIBLE_BELOW",SOURCE_LFP_HOLE_ADMISSIBLE_BELOW;
 "SOURCE_LFP_HOLE_ADMISSIBLE_MONO",SOURCE_LFP_HOLE_ADMISSIBLE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ADMISSIBLE CARRIER HOLES VERIFIED] %s\n%!" name)source_admissible_carrier_holes_theorems;;
