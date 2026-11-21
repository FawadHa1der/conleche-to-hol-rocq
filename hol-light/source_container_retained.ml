(* A stored container's complete lookup input is retained by environment
   extension. Missing optional results are preserved as well because every
   metadata name already has an exact prior constructor record. *)
open Con_leche;;
open Source_stored_container_parameters;;
open Source_group_former_lookup;;
open Source_resolution_lookup_growth;;
open Source_stored_group_row_coverage;;
let SOURCE_FILTER_MAP_AGREE = prove
 (`!xs:A list. !f g:A->B option. (!x. MEM x xs ==> f x=g x) ==>
   source_filterMap f xs=source_filterMap g xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FILTER_MAP;MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B option)h=g h /\ source_filterMap f t=source_filterMap g t` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_REWRITE_TAC[]]);;
let SOURCE_TARGET_CONTAINER_LOOKUP_GROWTH = prove
 (`!env next ind former caps.
   source_lookupGrowth env next /\ Env_find env ind=SOME(CIIndAll former caps) /\
   (!n. MEM n(caps_ctors caps) ==> ?ci. Env_find env n=SOME ci) ==>
   source_targetCtorsOf next ind=source_targetCtorsOf env ind`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find next ind=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `source_filterMap(\n. source_optionBind(Env_find next n)(source_nestCtorEntry ind))(caps_ctors caps)=
    source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors caps)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FILTER_MAP_AGREE THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Env_find next n=Env_find env n` (fun th->REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH];REWRITE_TAC[]]);;
let SOURCE_STORED_CONTAINER_LOOKUP_GROWTH = prove
 (`!S env cval blocks next ind np cs.
   source_lfpReadingState S env cval blocks /\ source_lfpShapeCoverage blocks /\ source_lookupGrowth env next /\
   source_targetCtorsOf env ind=SOME(np,cs) ==> source_targetCtorsOf next ind=SOME(np,cs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?former caps. Env_find env ind=SOME(CIIndAll former caps)`
    (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find env)`;`ind:kname`;`np:num`;`cs:(constant_val#num)list`]
     SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ind:kname`;`former:constant_val`;`caps:ind_caps`]SOURCE_LFP_FORMER_STATE_FIND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_READING_STATE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
    caps_ctors caps=source_lfpCtorNames D m` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_READING_STATE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;
     SOURCE_LFP_MEMBERS;SOURCE_NTH_OPTION_RUN;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`next:kenv`;`ind:kname`;`former:constant_val`;`caps:ind_caps`]
    SOURCE_TARGET_CONTAINER_LOOKUP_GROWTH) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?j. source_nthOption(source_lfpCtorNames D m)j=SOME n`(X_CHOOSE_TAC `j:num`) THENL
     [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`n:kname`]
      SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_STORED_CONTAINER_PRESENT_GROWTH = prove
 (`!S env cval blocks next ind former caps.
   source_lfpReadingState S env cval blocks /\ source_lfpShapeCoverage blocks /\ source_lookupGrowth env next /\
   Env_find env ind=SOME(CIIndAll former caps) ==>
   source_targetCtorsOf next ind=source_targetCtorsOf env ind`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find env)`;`ind:kname`;`former:constant_val`;`caps:ind_caps`]
    SOURCE_NEST_CONTAINER_PRESENT) THEN ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
  DISCH_THEN(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `cs:(constant_val#num)list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_CONTAINER_LOOKUP_GROWTH THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`] THEN
  ASM_REWRITE_TAC[]);;
let source_container_retained_theorems=[
 "SOURCE_FILTER_MAP_AGREE",SOURCE_FILTER_MAP_AGREE;
 "SOURCE_TARGET_CONTAINER_LOOKUP_GROWTH",SOURCE_TARGET_CONTAINER_LOOKUP_GROWTH;
 "SOURCE_STORED_CONTAINER_LOOKUP_GROWTH",SOURCE_STORED_CONTAINER_LOOKUP_GROWTH;
 "SOURCE_STORED_CONTAINER_PRESENT_GROWTH",SOURCE_STORED_CONTAINER_PRESENT_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER RETAINED VERIFIED] %s\n%!" name)source_container_retained_theorems;;
