(* A typed application of the installed singleton former yields a complete
   literal constructor witness. The candidate's row and fields are derived
   from the actual native carrier, with no recursive/Prop/eta restriction. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_data;;
open Source_projection_head_carrier;;
open Source_projection_singleton_row;;
open Source_projection_raw_carrier_fit;;
let projection_witness_debug name : tactic = fun goal -> print_endline name; print_goal goal; ALL_TAC goal;;
let SOURCE_LFP_PROJECTION_NATIVE_WITNESS = prove
 (`!S D env cval m n fcv caps cn cv np nf phi us rawps rawfs result values major.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll fcv caps) /\
   caps_ctors caps=[cn] /\ Env_find env cn=SOME(CICtor cv np nf) /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   np=LENGTH(source_lfpParams D) /\ source_lfpIndices D m=[] /\ LENGTH(values:V list)=np /\
   cv_type cv=source_mkPis(APPEND rawps rawfs)result /\ LENGTH rawps=np /\ LENGTH rawfs=nf /\
   spine_slots S(source_projectionHead S cval env phi n us)values /\
   st_IsTy S(spine_apps S(source_projectionHead S cval env phi n us)values) /\
   st_mem S major(spine_apps S(source_projectionHead S cval env phi n us)values) ==>
   ?xs:V list. LENGTH xs=nf /\
    source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
     (\k. st_empty S)(APPEND rawps rawfs)(APPEND values xs) /\
    major=source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m 0 xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env m n fcv caps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_SYNTAX_LOOKUP THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `m:num`;`n:kname`;`fcv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`us:klevel list`;
    `values:V list`;`major:V`]SOURCE_LFP_PROJECTION_HEAD_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  projection_witness_debug "WITNESS_HEAD_RETURN" THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `m:num`;`n:kname`;`fcv:constant_val`;`caps:ind_caps`;`cn:kname`;`cv:constant_val`;`np:num`;`nf:num`;
    `Level_substFn phi(source_lfpLparams D)us`;`source_consValues(values:V list)(\k:num. st_empty S)`;
    `source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues(values:V list)(\k:num. st_empty S))`;
    `source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)[]`;`j:num`;`xs:V list`]
    SOURCE_LFP_PROJECTION_SINGLETON_ROW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[SOURCE_LFP_CARRIER_TYPED];ALL_TAC] THEN
  projection_witness_debug "WITNESS_ROW_RETURN" THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `stored:kexpr list` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `xs:V list` THEN ASM_REWRITE_TAC[] THEN
  projection_witness_debug "WITNESS_LITERAL_FIT" THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`0`;`cv:constant_val`;`nf:num`;`us:klevel list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rawps:kexpr list`;`rawfs:kexpr list`;
    `result:kexpr`;`values:V list`;`xs:V list`;`stored:kexpr list`]SOURCE_LFP_PROJECTION_LITERAL_FIT) THEN
  ASM_REWRITE_TAC[]);;
let source_projection_native_witness_theorems=[
 "SOURCE_LFP_PROJECTION_NATIVE_WITNESS",SOURCE_LFP_PROJECTION_NATIVE_WITNESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION NATIVE WITNESS VERIFIED] %s\n%!" name)source_projection_native_witness_theorems;;
