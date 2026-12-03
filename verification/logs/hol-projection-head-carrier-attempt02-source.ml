(* The projection table's actual resolved head is the installed LFP former.
   Its typed parameter application yields the concrete carrier witness,
   including recursive and proposition-valued singleton families. *)
open Con_leche;;
open Source_projection_types;;
open Source_projection_carrier_witness;;
open Source_stored_lfp_former;;
open Source_stored_lfp_data;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_state;;
open Source_stored_lfp_parameters;;
open Source_block_telescope;;
let SOURCE_LFP_PROJECTION_HEAD = prove
 (`!S D env cval m n cv caps phi us.
   source_lfpFormerRecord S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   cv_lparams cv=source_lfpLparams D /\
   source_projectionHead S cval env phi n us=
    source_lfpNamedFormer S D m(Level_substFn phi(source_lfpLparams D)us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerValues S D env cval /\ source_lfpLevelParams D env`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`n:kname`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!psi:kname->num. (cval:kname->(kname->num)->V) n psi=source_lfpNamedFormer S D m psi` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpFormerValues S D env cval` THEN REWRITE_TAC[SOURCE_LFP_FORMER_VALUES] THEN
    DISCH_THEN(MP_TAC o SPECL[`m:num`;`n:kname`]) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PROJECTION_HEAD] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `\i:num. st_pt S`;`n:kname`;`us:klevel list`;`CIIndAll cv caps`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[toConstantVal]);;
let SOURCE_LFP_PROJECTION_HEAD_CARRIER = prove
 (`!S D env cval m n cv caps phi us ps major.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_lfpIndices D m=[] /\ LENGTH(ps:V list)=LENGTH(source_lfpOwnParams D m) /\
   spine_slots S(source_projectionHead S cval env phi n us)ps /\
   st_IsTy S(spine_apps S(source_projectionHead S cval env phi n us)ps) /\
   st_mem S major(spine_apps S(source_projectionHead S cval env phi n us)ps) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)us)(\i. st_empty S)(source_lfpParams D)ps /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues ps(\i. st_empty S)) /\
   ?j xs. source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues ps(\i. st_empty S))
     (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues ps(\i. st_empty S)))m
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)[])j xs /\
    major=source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_LFP_PROJECTION_HEAD) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_lfpCore S D /\ source_lfpParameterCoherence S D /\ m<source_lfpWidth D`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_MEMBERS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`n:kname`;
    `Level_substFn phi(source_lfpLparams D)us`;`ps:V list`;`major:V`]
    SOURCE_LFP_PROJECTION_CARRIER_CASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM(ASSUME
    `source_projectionHead S cval env phi n us=source_lfpNamedFormer S D m(Level_substFn phi(source_lfpLparams D)us)`)];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `source_lfpParameterCoherence S D` THEN REWRITE_TAC[SOURCE_LFP_PARAMETER_COHERENCE] THEN
    DISCH_THEN(MP_TAC o SPECL[`m:num`;`n:kname`;`Level_substFn phi(source_lfpLparams D)us`;
      `\i:num. st_empty S`;`ps:V list`]) THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC[`j:num`;`xs:V list`] THEN ASM_REWRITE_TAC[]]);;
let source_projection_head_carrier_theorems=[
 "SOURCE_LFP_PROJECTION_HEAD",SOURCE_LFP_PROJECTION_HEAD;
 "SOURCE_LFP_PROJECTION_HEAD_CARRIER",SOURCE_LFP_PROJECTION_HEAD_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION HEAD CARRIER VERIFIED] %s\n%!" name)source_projection_head_carrier_theorems;;
