(* Only an actually expandable positive-parameter container needs a stored
   datum. Primitive noncontainers retain their native interpretations. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_former_positions;;
open Source_nat_growth;;
open Source_nest_records;;
open Source_target_major;;
open Source_container_former_retention;;
open Source_container_lookup_scope;;
open Source_group_former_lookup;;
open Source_stored_prior_records;;
open Source_accepted_former_model;;
open Source_block_formers;;
open Source_resolution_lookup_growth;;
open Source_resolution_syntax;;
let SOURCE_LFP_CONTAINER_COVER = new_definition
 `source_lfpContainerCover env blocks <=> !n np cs.
   source_targetCtorsOf env n=SOME(np,cs) /\ 0<np ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n`;;
let SOURCE_LFP_PRIOR_CONTAINER_COVER = new_definition
 `source_lfpPriorContainerCover prior env blocks <=> !n np cs.
   source_resolved prior n /\ source_targetCtorsOf env n=SOME(np,cs) /\ 0<np ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n`;;
let SOURCE_LFP_CONTAINER_COVER_REFL = prove
 (`!env blocks. source_lfpContainerCover env blocks ==> source_lfpPriorContainerCover env env blocks`,
  REWRITE_TAC[SOURCE_LFP_CONTAINER_COVER;SOURCE_LFP_PRIOR_CONTAINER_COVER] THEN MESON_TAC[]);;
let SOURCE_ACCEPTED_FORMERS_CONTAINER_COVER = prove
 (`!r env p isRec out cvs p1 blocks.
   source_lfpContainerCover env blocks /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_lfpPriorContainerCover env out blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh env cvs /\ out=source_consBlockInds p1 isRec cvs 0 env /\
    source_lookupGrowth env out` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_FRESH THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[];
      MP_TAC(REWRITE_RULE[SOURCE_BLOCK_INDS_RUN](ASSUME `source_checkBlockInds r env p isRec=INR(out,cvs,p1)`)) THEN MESON_TAC[];
      MATCH_MP_TAC SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_PRIOR_CONTAINER_COVER] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`np:num`;`cs:(constant_val#num)list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?former caps. Env_find out n=SOME(CIIndAll former caps)`
    (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find out)`;`n:kname`;`np:num`;`cs:(constant_val#num)list`]
      SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_resolved env n` THEN REWRITE_TAC[SOURCE_RESOLVED] THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)(ISPEC `Env_find env n`(cases "option")) THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH;injectivity "option"]];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetCtorsOf out n=source_targetCtorsOf env n` ASSUME_TAC THENL
   [MP_TAC(SPECL[`cvs:constant_val list`;`env:kenv`;`p1:source_block_shape`;`isRec:bool`;`0`;
      `n:kname`;`former:constant_val`;`caps:ind_caps`]SOURCE_FORMERS_TARGET_CONTAINER_RETAINED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th ->
      ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME `out=source_consBlockInds p1 isRec cvs 0 env`)]th))];ALL_TAC] THEN
  MP_TAC(SPECL[`n:kname`;`np:num`;`cs:(constant_val#num)list`]
    (REWRITE_RULE[SOURCE_LFP_CONTAINER_COVER](ASSUME `source_lfpContainerCover env blocks`))) THEN ASM_MESON_TAC[]);;
let source_positive_container_coverage_theorems=[
 "SOURCE_LFP_CONTAINER_COVER_REFL",SOURCE_LFP_CONTAINER_COVER_REFL;
 "SOURCE_ACCEPTED_FORMERS_CONTAINER_COVER",SOURCE_ACCEPTED_FORMERS_CONTAINER_COVER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE CONTAINER COVERAGE VERIFIED] %s\n%!" name)source_positive_container_coverage_theorems;;
