(* Checked stored return guards make the executed container filter total.
   Its constructor slots therefore coincide with the persistent field rows. *)
open Con_leche;;
open Source_filter_map_positions;;
open Source_stored_group_row_coverage;;
open Source_stored_lfp_shape;;
open Source_stored_container_parameters;;
let SOURCE_NEST_CONTAINER_CTOR_LIST = prove
 (`!ctx ind former caps actual cs.
   source_ctxFind ctx ind=SOME(CIIndAll former caps) /\ source_nestContainer ctx ind=SOME(actual,cs) ==>
   cs=MAP(\x:constant_val#num#num. (FST x,SND(SND x)))
    (source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestContainer ctx ind=SOME(actual,cs)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER;LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPEC `source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps)`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `head:constant_val#num#num`(X_CHOOSE_THEN `tail:(constant_val#num#num)list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ;MAP] THEN MESON_TAC[]);;
let SOURCE_LFP_NAMED_RETURN_ENTRY = prove
 (`!S D env m ind j name.
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpNames D)m=SOME ind /\
   source_nthOption(source_lfpCtorNames D m)j=SOME name ==>
   ?cv nf. cv_name cv=name /\ Env_find env name=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_nestCtorEntry ind(CICtor cv(LENGTH(source_lfpParams D))nf)=SOME(cv,(LENGTH(source_lfpParams D),nf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`name:kname`]
    SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`name:kname`;
    `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP) THEN
  ASM_REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `support:kenv`(X_CHOOSE_THEN `actual:kname`(X_CHOOSE_THEN `ni:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `actual:kname=ind` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_NTH;injectivity "option"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RETURN_CHECKED_CONTAINER_ENTRY THEN
  MAP_EVERY EXISTS_TAC[`support:kenv`;`cv_lparams cv`;`ni:num`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_CONTAINER_FILTER_TOTAL = prove
 (`!S D env m ind former caps.
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpNames D)m=SOME ind /\ source_lfpFormerEntry D env m ind former caps ==>
   ALL(\name. ?entry. source_optionBind(Env_find env name)(source_nestCtorEntry ind)=SOME entry)(caps_ctors caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `caps_ctors caps=source_lfpCtorNames D m` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `name:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. source_nthOption(source_lfpCtorNames D m)j=SOME name`(X_CHOOSE_TAC `j:num`) THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`ind:kname`;`j:num`;`name:kname`]
    SOURCE_LFP_NAMED_RETURN_ENTRY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(cv:constant_val,(LENGTH(source_lfpParams D),nf:num))` THEN ASM_REWRITE_TAC[SOURCE_OPTION_BIND]);;
let SOURCE_LFP_CONTAINER_CTOR_POSITION = prove
 (`!S D env m ind former caps ctx actual cs j name cv nf.
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpNames D)m=SOME ind /\ source_lfpFormerEntry D env m ind former caps /\
   source_ctxFind ctx=Env_find env /\ source_nestContainer ctx ind=SOME(actual,cs) /\
   source_nthOption(source_lfpCtorNames D m)j=SOME name /\
   Env_find env name=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
   source_nthOption cs j=SOME(cv,nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`ind:kname`;
    `former:constant_val`;`caps:ind_caps`]SOURCE_LFP_CONTAINER_FILTER_TOTAL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`ind:kname`;`j:num`;`name:kname`]
    SOURCE_LFP_NAMED_RETURN_ENTRY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ctor:constant_val=cv /\ (fields:num)=nf` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env ind=SOME(CIIndAll former caps) /\ caps_ctors caps=source_lfpCtorNames D m` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(source_lfpCtorNames D m))j=
    SOME((cv:constant_val),(LENGTH(source_lfpParams D),nf:num))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FILTER_MAP_TOTAL_NTH THEN EXISTS_TAC `name:kname` THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_BIND] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`ind:kname`;`former:constant_val`;`caps:ind_caps`;`actual:num`;`cs:(constant_val#num)list`]
    SOURCE_NEST_CONTAINER_CTOR_LIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP;FST;SND]);;
let source_stored_container_positions_theorems=[
 "SOURCE_NEST_CONTAINER_CTOR_LIST",SOURCE_NEST_CONTAINER_CTOR_LIST;
 "SOURCE_LFP_NAMED_RETURN_ENTRY",SOURCE_LFP_NAMED_RETURN_ENTRY;
 "SOURCE_LFP_CONTAINER_FILTER_TOTAL",SOURCE_LFP_CONTAINER_FILTER_TOTAL;
 "SOURCE_LFP_CONTAINER_CTOR_POSITION",SOURCE_LFP_CONTAINER_CTOR_POSITION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CONTAINER POSITIONS VERIFIED] %s\n%!" name)source_stored_container_positions_theorems;;
