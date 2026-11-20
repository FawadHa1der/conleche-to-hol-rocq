(* Every persistent constructor field row is visited by the actual mutual
   container walk. The checked raw return head discharges its filter test. *)
open Con_leche;;
open Source_container_ctor_coverage;;
open Source_stored_ctor_return_guards;;
open Source_stored_lfp_signature;;
open Source_projected_member_metadata;;
let SOURCE_NEST_CONTAINER_PRESENT = prove
 (`!ctx name cv caps. source_ctxFind ctx name=SOME(CIIndAll cv caps) ==>
   ?actual local. source_nestContainer ctx name=SOME(actual,local)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER;LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPEC `source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry name))(caps_ctors caps)`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `head:constant_val#num#num`(X_CHOOSE_THEN `tail:(constant_val#num#num)list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_LFP_GROUP_ROW_COVERAGE = prove
 (`!S D env ctx names np cs m j fs.
   source_lfpFormerSyntax D env /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name(source_lfpNames D) ==> MEM name names) /\
   source_nestGroupCtors ctx np names=INR cs /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs ==>
   ?cv nf. MEM(cv,nf)cs /\ source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpConstructorDomains S D env` THEN REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
    `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP) THEN
  ASM_REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `support:kenv`
    (X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `ni:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)m=SOME name` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_NTH];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(name:kname)names` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `?former caps. source_lfpFormerEntry D env m name former caps`
   (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx name=SOME(CIIndAll former caps) /\
    caps_ctors caps=source_lfpCtorNames D m` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `?actual local. source_nestContainer ctx name=SOME(actual,local)`
   (X_CHOOSE_THEN `actual:num`(X_CHOOSE_THEN `local:(constant_val#num)list` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_NEST_CONTAINER_PRESENT];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestCtorEntry name(CICtor cv(LENGTH(source_lfpParams D))nf)=SOME(cv,(LENGTH(source_lfpParams D),nf))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETURN_CHECKED_CONTAINER_ENTRY THEN
    MAP_EVERY EXISTS_TAC[`support:kenv`;`cv_lparams cv`;`ni:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM((cv:constant_val),(nf:num))local` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CONTAINER_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`name:kname`;`former:constant_val`;`caps:ind_caps`;
      `actual:num`;`cv_name cv`;`LENGTH(source_lfpParams D)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NEST_GROUP_CTOR_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`ctx:source_nest_ctx`;`np:num`;`name:kname`;`actual:num`;`local:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[]);;
let source_stored_group_row_coverage_theorems=[
 "SOURCE_NEST_CONTAINER_PRESENT",SOURCE_NEST_CONTAINER_PRESENT;
 "SOURCE_LFP_GROUP_ROW_COVERAGE",SOURCE_LFP_GROUP_ROW_COVERAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP ROW COVERAGE VERIFIED] %s\n%!" name)source_stored_group_row_coverage_theorems;;
